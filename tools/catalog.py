#!/usr/bin/env python3
"""Maintain the local catalogue. No network requests or submission actions."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import unicodedata
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GITHUB = "https://github.com/ZzxsA/GPT-Proof"
HEX = "https://hexagonmath.org/abs/"
REGISTRY = "registry.json"
STATES = {"locked": "已锁定", "research": "研究中", "follow_up": "后续研究", "ready": "待投稿"}
KINDS = {"draft": "稿件", "proof": "证明", "note": "笔记", "tool": "工具", "preprint": "预印本"}
BANNER = "<!-- Generated from registry.json by tools/catalog.py build -->"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def no_duplicate_keys(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, f"Duplicate JSON key {k}")
        result[k] = v
    return result


def parse(text):
    return json.loads(text, object_pairs_hook=no_duplicate_keys)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def normalized(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text).casefold() if c.isalnum())


def local(name):
    p = ROOT / name
    require(name and not name.startswith("/") and ".." not in name.split("/")
            and p.resolve().is_relative_to(ROOT) and p.resolve() == p, f"Unsafe path {name}")
    require(p.exists(), f"Missing file or directory {name}")
    return p


def unique(seen, key, owner):
    require(key, f"Empty key for {owner}")
    other = seen.setdefault(key, owner)
    require(other == owner, f"Duplicate content or key for {owner} and {other}")


def previous(base):
    if not base:
        return None
    require(base == "HEAD" or re.fullmatch(r"[0-9a-f]{40}", base), "Use a full base commit SHA")
    if base == "0" * 40:
        return None
    if not git("ls-tree", base, "--", REGISTRY):
        return None
    return parse(git("show", f"{base}:{REGISTRY}"))


def compare_locks(before, after):
    """The trusted registry is read from Git, never from the proposed files."""
    if before is None:
        return
    current = {w["id"]: w for w in after["works"]}
    for work in before["works"]:
        key = work["id"]
        new = current.get(key)
        if work["status"] != "locked":
            if "superseded_by" in work:
                require(new and "superseded_by" in new, f"{key} removed from historical records")
            if work.get("editions"):
                require(new, f"{key} removed from edition history")
            if new:
                prior = work.get("editions", [])
                require(new.get("editions", [])[:len(prior)] == prior, f"{key} changed edition history")
                if "founding_credit_commit" in work or prior:
                    for field in ("founding_credit_commit", "founding_credit_sha256"):
                        require(new.get(field) == work.get(field), f"{key} changed founding credit baseline")
                if prior or new.get("editions"):
                    for field in ("path", "materials"):
                        require(new.get(field) == work.get(field), f"{key} changed founding {field}")
                for field in ("first_path_commit", "committed_at"):
                    require(work[field] == new[field], f"{key} changed initial field {field}")
            continue
        require(new and new["status"] == "locked", f"{key} cannot be removed or unlocked")
        for field in ("title", "path", "scope", "first_path_commit", "committed_at", "pinned_commit"):
            require(work.get(field) == new.get(field), f"{key} changed frozen field {field}")
        require(new.get("editions", []) == work.get("editions", []), f"{key} changed edition history")
        for field in ("founding_credit_commit", "founding_credit_sha256"):
            require(new.get(field) == work.get(field), f"{key} changed founding credit baseline")
        if work.get("editions"):
            require(new.get("materials") == work.get("materials"), f"{key} changed founding materials")
        old, fresh = work["hexagon"], new["hexagon"]
        for field in ("id", "publishedAt", "cited_commit", "cited_tree_oids", "protected_at_commit"):
            require(old[field] == fresh[field], f"{key} changed {field}")
        prior = old["versions"]
        require(prior == fresh["versions"][:len(prior)], f"{key} changed archived versions")
        for name, sha in old["protected_sha256"].items():
            require(fresh["protected_sha256"].get(name) == sha, f"Removed or changed lock on {name}")


def check_history(work):
    sha = work["first_path_commit"]
    actual = int(git("show", "-s", "--format=%ct", sha))
    stamp = datetime.fromtimestamp(actual, timezone.utc).isoformat().replace("+00:00", "Z")
    require(stamp == work["committed_at"], f"Incorrect Git timestamp for {work['id']}")
    git("cat-file", "-e", sha + ":" + work["path"])
    first = git("log", "--format=%H", "--diff-filter=A", work.get("pinned_commit", "HEAD"),
                "--", work["path"]).splitlines()
    require(first and first[-1] == sha, f"Incorrect first path commit for {work['id']}")
    credit = work.get("founding_credit_commit")
    if credit:
        # An explicitly authorised historical credit-only patch predating the
        # numbered-edition workflow must not reset the first path timestamp.
        # Only this exact insertion is admitted; substantive changes remain forbidden.
        for ancestor, descendant in [(sha, credit), (credit, "HEAD")]:
            require(subprocess.run(["git", "merge-base", "--is-ancestor", ancestor, descendant],
                                   cwd=ROOT, capture_output=True).returncode == 0,
                    f"Invalid founding credit ancestry: {work['id']}")
        original = subprocess.check_output(["git", "show", sha + ":" + work["path"]], cwd=ROOT)
        credited = subprocess.check_output(["git", "show", credit + ":" + work["path"]], cwd=ROOT)
        marker = b"\\maketitle\n"
        line = b"\\par\\noindent{\\centering\\small GPT (OpenAI), AI contributor\\par}\n"
        require(original.count(marker) == 1 and
                credited == original.replace(marker, marker + line, 1),
                f"Founding credit patch is not credit-only: {work['id']}")
        require(hashlib.sha256(credited).hexdigest() == work["founding_credit_sha256"],
                f"Founding credit digest mismatch: {work['id']}")
    if work.get("editions") or credit:
        for path in [work["path"], *work.get("materials", {}).values()]:
            revision = credit if credit and path == work["path"] else sha
            founding = subprocess.check_output(["git", "show", revision + ":" + path], cwd=ROOT)
            require(hashlib.sha256(founding).hexdigest() == digest(local(path)),
                    f"Founding edition changed: {path}")
    if "pinned_commit" in work:
        for path in [work["path"], *work.get("materials", {}).values()]:
            git("cat-file", "-e", work["pinned_commit"] + ":" + path)
        content = subprocess.check_output(["git", "show", work["pinned_commit"] + ":" + work["path"]], cwd=ROOT)
        require(hashlib.sha256(content).hexdigest() == work["pinned_sha256"], f"Bad pinned digest for {work['id']}")
    if "hexagon" in work:
        h = work["hexagon"]
        for path, expected in h["protected_sha256"].items():
            content = subprocess.check_output(["git", "show", h["protected_at_commit"] + ":" + path], cwd=ROOT)
            require(hashlib.sha256(content).hexdigest() == expected, f"Wrong lock baseline {path}")
        for path, oid in h["cited_tree_oids"].items():
            require(git("rev-parse", h["cited_commit"] + ":" + path) == oid, f"Wrong tree {path}")


def check_release(work, fingerprints, inventory):
    key = work["id"]
    h = work["hexagon"]
    require(re.fullmatch(r"\d{4}\.\d{5}", h["id"]), f"Invalid Hexagon ID for {key}")
    require(re.fullmatch(r"[0-9a-f]{40}", h["cited_commit"]), f"Bad source commit for {key}")
    require(re.fullmatch(r"[0-9a-f]{40}", h["protected_at_commit"]), f"Bad lock baseline for {key}")
    require(h["versions"] and h["cited_tree_oids"], f"No versions or source snapshot for {key}")
    require(work["path"] in h["protected_sha256"], f"Missing primary lock for {key}")
    for path, value in h["protected_sha256"].items():
        require(digest(local(path)) == value, f"Frozen research file changed: {path}")
        unique(fingerprints, value, key)
    for number, version in enumerate(h["versions"], start=1):
        vid = f"{h['id']}v{number}"
        require(version["id"] == vid, f"Expected consecutive version {vid}")
        folder = f"publications/{h['id']}/v{number}"
        required = {"main.tex", "paper.pdf", "record.json"}
        require(set(version["sha256"]) == required, f"Incomplete snapshot {vid}")
        for name, sha in version["sha256"].items():
            path = f"{folder}/{name}"
            inventory.add(path)
            require(digest(local(path)) == sha, f"Archive digest mismatch: {path}")
            if name != "record.json":
                unique(fingerprints, sha, key)
        meta = parse(local(folder + "/record.json").read_text(encoding="utf-8"))
        require(meta["identifier"] == h["id"] and meta["versionNumber"] == number
                and meta["versionId"] == vid and meta["publishedAt"] == h["publishedAt"]
                and meta["versionCreatedAt"] == version["versionCreatedAt"]
                and meta["authors"] and meta["title"], f"Metadata mismatch for {vid}")
        files = {x["kind"]: x for x in meta["files"]}
        for kind, name in [("source", "main.tex"), ("paper", "paper.pdf")]:
            require(files[kind]["sha256"] == version["sha256"][name] and
                    files[kind]["sizeBytes"] == (ROOT / folder / name).stat().st_size,
                    f"Mismatch with recorded Hexagon data for {vid} {kind}")


def required_comparisons(work, works):
    return set(work["related"]) | {w["id"] for w in works
        if w["topic"] == work["topic"] and w["status"] == "locked" and w["id"] != work["id"]}


def verify(data, before=None, history=False):
    require(data["schema"] == 1 and data["repository"] == "ZzxsA/GPT-Proof", "Unknown registry format")
    works = data["works"]
    require(works and len({w["id"] for w in works}) == len(works), "Missing or repeated work ID")
    compare_locks(before, data)
    lookup = {w["id"]: w for w in works}
    ids = set(lookup)
    for w in works:
        seen = {w["id"]}
        cursor = w
        while "superseded_by" in cursor:
            key = cursor["superseded_by"]
            require(cursor["status"] != "locked" and key in lookup and key not in seen
                    and lookup[key]["topic"] == w["topic"],
                    f"Invalid or cyclic supersession for {w['id']}")
            seen.add(key)
            cursor = lookup[key]
    fingerprints, paths, titles, platform_ids, claims = {}, {}, {}, {}, {}
    inventory = set()
    for topic in data["topics"]:
        require(re.fullmatch("[a-z0-9-]+", topic), f"Bad topic {topic}")
    for w in works:
        key = w["id"]
        require(re.fullmatch("[a-z0-9-]+", key) and w["topic"] in data["topics"], f"Invalid key or topic {key}")
        require(w["status"] in STATES and w["kind"] in KINDS, f"Invalid status or type for {key}")
        require(w["status"] == "locked" if "hexagon" in w else w["status"] != "locked",
                f"Lock/record mismatch for {key}")
        require(key not in w["related"] and set(w["related"]) <= ids, f"Bad citation for {key}")
        require(w["status"] != "follow_up" or w["related"], f"Missing predecessor for {key}")
        require(re.fullmatch(r"[0-9a-f]{40}", w["first_path_commit"]), f"Bad commit for {key}")
        require(w["committed_at"].endswith('Z'), f"Git time must be UTC for {key}")
        if "founding_credit_commit" in w:
            require(re.fullmatch(r"[0-9a-f]{40}", w["founding_credit_commit"])
                    and w["path"].endswith(".tex") and "pinned_commit" not in w,
                    f"Bad founding credit baseline for {key}")
            require(re.fullmatch(r"[0-9a-f]{64}", w.get("founding_credit_sha256", ""))
                    and digest(local(w["path"])) == w["founding_credit_sha256"],
                    f"Founding credit digest mismatch: {key}")
        else:
            require("founding_credit_sha256" not in w, f"Missing founding credit commit: {key}")
        unique(paths, w["path"], key)
        unique(titles, normalized(w["title"]), key)
        unique(claims, normalized(w["scope"]), key)
        if "pinned_commit" in w:
            require(re.fullmatch(r"[0-9a-f]{40}", w["pinned_commit"]), f"Bad pin for {key}")
            require(re.fullmatch("[0-9a-f]{64}", w["pinned_sha256"]), f"Bad pin digest for {key}")
            unique(fingerprints, w["pinned_sha256"], key)
        else:
            for path in [w["path"], *w.get("materials", {}).values()]:
                p = local(path)
                if p.is_file() and (path == w["path"] or p.suffix in (".pdf", ".tex")):
                    unique(fingerprints, digest(p), key)
        editions = w.get("editions", [])
        require(isinstance(editions, list), f"Bad editions for {key}")
        if editions:
            require(w["status"] in {"research", "follow_up", "locked"} and "pinned_commit" not in w,
                    f"Editions require unpinned research or its archived release: {key}")
            dirs = {str(Path(w["path"]).parent)}
            for ed in editions:
                f = ed["path"]
                folder = Path(f).parent
                require(str(folder) not in dirs, f"Edition needs a new directory: {f}")
                dirs.add(str(folder))
                files = [f, *ed.get("materials", {}).values()]
                require(set(files) == set(ed["sha256"]) and len(set(files)) == len(files),
                        f"Bad edition manifest: {f}")
                for path in files:
                    require(Path(path).parent == folder, f"Edition file outside version directory: {path}")
                    unique(paths, path, key)
                    expected = ed["sha256"][path]
                    require(digest(local(path)) == expected, f"Edition digest mismatch: {path}")
                    if path == f or Path(path).suffix in (".pdf", ".tex"):
                        unique(fingerprints, expected, key)
        if "hexagon" in w:
            unique(platform_ids, w["hexagon"]["id"], key)
            check_release(w, fingerprints, inventory)
        if w["status"] == "ready":
            review = w.get("review", {})
            candidate = w["pinned_sha256"] if "pinned_commit" in w else digest(local(w["path"]))
            require(review.get("sha256") == candidate, f"Unreviewed manuscript version for {key}")
            require(review.get("delta", "").strip() and isinstance(review.get("compared"), list)
                    and required_comparisons(w, works) <= set(review["compared"]) <= ids - {key}
                    and review.get("history_checked") is True,
                    f"Missing comparison or submission history for {key}")
        if history:
            check_history(w)
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT/"publications").rglob("*")
              if p.is_file() and p != ROOT/"publications/README.md"}
    require(inventory == actual, f"Unregistered or missing archive files: {sorted(actual ^ inventory)}")
    indexed = {p for w in works if "pinned_commit" not in w
               for entry in [w, *w.get("editions", [])]
               for p in [entry["path"], *entry.get("materials", {}).values()]}
    return {p.relative_to(ROOT).as_posix() for p in (ROOT / "research").rglob("*.pdf")} - indexed



def link(text, url):
    return f"[{text}]({url})"


def source(work, path, prefix):
    if "pinned_commit" in work:
        return f"{GITHUB}/blob/{work['pinned_commit']}/{path}"
    return prefix + path


def current_edition(w):
    return w["editions"][-1] if w.get("editions") else w


def work_link(w, prefix, label=None):
    edition = current_edition(w)
    return link(label or w["title"], source(edition, edition["path"], prefix))


def locked_works(data):
    return sorted((w for w in data["works"] if "hexagon" in w),
                  key=lambda w: w["hexagon"]["publishedAt"], reverse=True)


def render_index(data, groups):
    records = locked_works(data)
    count = sum(len(w["hexagon"]["versions"]) for w in records)
    active_count = sum(map(len, groups.values()))
    rows = [BANNER, "# Research catalogue · 研究目录", "",
            "[Repository · 仓库](README.md)　/　[Version archive · 投稿版本](publications/README.md)"
            "　/　[Submission policy · 投稿规则](CONTRIBUTING.md)", "",
            f"Browse {len(groups)} topics and {len(records)} Hexagon preprints in {count} versions. "
            "Each topic links to the original papers, proofs, code and notes.", "",
            f"共 {active_count} 个当前资料入口，合并前的条目仍保留在登记表中。"
            "题名直达原文，专题页说明结论范围与前后关系。", "",
            "| Topic · 专题 | Reading guide · 主题 | Entries · 入口 |",
            "| --- | --- | ---: |"]
    for key, topic in data["topics"].items():
        a = link(topic["title"], f"topics/{key}/README.md")
        rows.append(f"| {a} | {topic['focus']} | {len(groups[key])} |")
    rows += ["", "## Hexagon preprints · 最新版", "",
             "One current version per paper. Earlier versions, Git snapshots and timestamps are in "
             "the [version archive](publications/README.md). Git and platform dates are separate (UTC).", "",
             "| First Git · 首次入库 | First public · 首次公开 | Latest PDF · 最新论文 | Hexagon · 最新记录 |",
             "| --- | --- | --- | --- |"]
    for w in records:
        h = w["hexagon"]
        version = h["versions"][-1]["id"]
        latest = f"publications/{h['id']}/v{len(h['versions'])}/paper.pdf"
        first = link(w["committed_at"][:10], f"{GITHUB}/commit/{w['first_path_commit']}")
        rows.append(f"| {first} | {h['publishedAt'][:10]} | {link(w['title'], latest)} | "
                    f"{link(version, HEX + version)} |")
    drafts = [w for w in data["works"] if "superseded_by" not in w
              and w["path"].startswith("research/drafts/") and "pinned_commit" in w]
    if drafts:
        rows += ["", "## Review drafts · 审阅稿", "",
                 "These links open fixed Git snapshots. 审阅稿保留原提交，投稿史需要单独核对。", ""]
        for w in drafts:
            first = link(w["committed_at"][:10], f"{GITHUB}/commit/{w['first_path_commit']}")
            rows.append(f"- {work_link(w, '')} · {first}　{w['scope']}")
    rows += ["", "## Reading the records · 查阅记录", "",
             "- [Version archive · 逐版核对](publications/README.md) 包含原始 PDF、TeX、署名、时间和 Git 快照。",
             "- [Registry · 登记表](registry.json) 记录每个入口的稳定编号、首个路径提交、关联研究和文件校验值。",
             "- [Submission policy · 投稿规则](CONTRIBUTING.md) 说明如何引用旧结论、追加版本和避免重复投稿。",
             "- 研究状态用于整理材料。证明范围、作者和贡献以各版原文为准。"]
    return rows


def render_topic(key, topic, entries, lookup):
    rows = [BANNER, "# " + topic["title"], "",
            "[Catalogue · 全部专题](../../CATALOG.md)　/　[Hexagon · 逐版归档](../../publications/README.md)", "",
            topic["guide"], ""]
    if key == "collatz":
        rows += ["[Inverse series · 逆路径系列](../../research/collatz-inverse/README.md)"
                 "　/　[中文综述](../../research/collatz-inverse/overview-zh.md)", ""]
    rows += ["Dates link to the first recorded commit for each path (UTC). "
             "日期链接到原路径首次入库的提交。研究状态仅用于整理。"]
    section = None
    for w in entries:
        if section != w["section"]:
            section = w["section"]
            if section:
                rows += ["", "## " + section]
            rows += ["", "| Work · 原文 | Scope · 内容与关联 | First Git · 首次入库 | Record · 记录 |",
                     "| --- | --- | --- | --- |"]
        main = work_link(w, "../../")
        edition = current_edition(w)
        extra = [link(k, source(edition, v, "../../")) for k, v in edition.get("materials", {}).items()]
        scope = w["scope"]
        if "hexagon" in w:
            h = w["hexagon"]
            main = link(w["title"], f"../../publications/{h['id']}/v{len(h['versions'])}/paper.pdf")
            extra.insert(0, work_link(w, "../../", "Git"))
            extra.append(link("Hexagon", HEX + h["versions"][-1]["id"]))
            scope += h["relationship"]
        if extra:
            main += "<br>" + " · ".join(extra)
        if w["related"]:
            links = [work_link(lookup[k], "../../", k) for k in w["related"]]
            scope += "<br>关联 " + " · ".join(links)
        stamp = link(w["committed_at"][:10], f"{GITHUB}/commit/{w['first_path_commit']}")
        status = f"{KINDS[w['kind']]} · {STATES[w['status']]}<br>`{w['id']}`"
        rows.append(f"| {main} | {scope} | {stamp} | {status} |")
    return rows


def render_archive(data):
    rows = [BANNER, "# Hexagon versions · 投稿版本", "",
            "[Research catalogue · 研究目录](../CATALOG.md)　/　[Registry · 登记表](../registry.json)"
            "　/　[Policy · 投稿规则](../CONTRIBUTING.md)", "",
            "Each version has its own PDF, TeX source and selected public metadata. "
            "See each record for the original credit, contribution statement, licence and file digests.", "",
            "Git 日期取原路径首次入库的提交时间。引用快照对应论文指向的 Git 版本。"
            "Hexagon 首次公开时间取 `publishedAt`，每版创建时间按平台 `versionCreatedAt` 原样列出。"
            "归档提交另有日期，三类时间各自保留。"]
    for w in locked_works(data):
        h = w["hexagon"]
        first = link(w["committed_at"], f"{GITHUB}/blob/{w['first_path_commit']}/{w['path']}")
        cited = h["cited_commit"]
        trees = [link(path.split("/")[-1], f"{GITHUB}/tree/{cited}/{path}") for path in h["cited_tree_oids"]]
        baseline = h["protected_at_commit"]
        rows += ["", f"## {h['id']} · {w['title']}", "",
                 f"{h['relationship']}", "",
                 f"- Hexagon 首次公开　{h['publishedAt']}",
                 f"- Git 原路径首次提交　{first} · {work_link(w, '../', '当前路径')}",
                 f"- 引用快照　{link(cited[:10], GITHUB + '/commit/' + cited)} · " + " · ".join(trees),
                 f"- 锁定前的仓库版本　{link(baseline[:10], GITHUB + '/commit/' + baseline)}",
                 "", "| Hexagon | Version created · 创建时间 | Authors · 署名 | Archive · 原文件与记录 |",
                 "| --- | --- | --- | --- |"]
        for n, v in enumerate(h["versions"], 1):
            folder = f"{h['id']}/v{n}"
            meta = parse(local(f"publications/{folder}/record.json").read_text(encoding="utf-8"))
            authors = ", ".join(a["name"] for a in meta["authors"])
            assets = " · ".join(link(label, folder + "/" + name)
                                for label, name in [("PDF", "paper.pdf"), ("TeX", "main.tex"), ("Record", "record.json")])
            rows.append(f"| {link(v['id'], HEX + v['id'])} | {v['versionCreatedAt']} | {authors} | {assets} |")
    return rows


def pages(data):
    lookup = {w["id"]: w for w in data["works"]}
    groups = {t: [w for w in data["works"] if w["topic"] == t and "superseded_by" not in w]
              for t in data["topics"]}
    result = {"CATALOG.md": render_index(data, groups), "publications/README.md": render_archive(data)}
    for t, entries in groups.items():
        result[f"topics/{t}/README.md"] = render_topic(t, data["topics"][t], entries, lookup)
    return {path: "\n".join(lines) + "\n" for path, lines in result.items()}


def sync_pages(data, build=False):
    for name, content in pages(data).items():
        file = ROOT / name
        require(file.resolve() == file, f"Unsafe generated path {name}")
        if build:
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(content, encoding="utf-8")
        else:
            require(file.is_file() and file.read_text(encoding="utf-8") == content,
                    f"Stale page {name}. Run python3 tools/catalog.py build")


def review(data, key):
    works = data["works"]
    target = next((w for w in works if w["id"] == key), None)
    require(target, f"Unknown work ID {key}")
    print(f"{key} ({target['status']})  {target['title']}\n{target['scope']}")
    if "hexagon" in target:
        print("Locked. See", HEX + target['hexagon']['versions'][-1]['id'])
        return 1
    print("Compare earlier results, related drafts and existing submissions:")
    for w in works:
        if w["id"] == key:
            continue
        if (w["id"] in target["related"] or key in w["related"] or w["topic"] == target["topic"]
                or "hexagon" in w):
            ref = w["hexagon"]["id"] if "hexagon" in w else w["status"]
            print(f"  {w['id']} ({ref})  {w['scope']}")
    if target["status"] != "ready":
        print("Hold. Record the new claim and check public and private submission history.")
        return 1
    print("Proposed new result:", target["review"]["delta"])
    print("Owner decision required. No submission action was taken.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("build", "check", "review"))
    parser.add_argument("work_id", nargs="?")
    parser.add_argument("--base", default="HEAD", help="Trusted earlier Git commit, default HEAD")
    parser.add_argument("--history", action="store_true", help="Verify dates, pins and cited trees in full clone")
    args = parser.parse_args()
    if (args.command == "review") != bool(args.work_id):
        parser.error("Only review takes a work ID")
    data = parse(local(REGISTRY).read_text(encoding="utf-8"))
    missing = verify(data, previous(args.base), args.history)
    sync_pages(data, build=args.command == "build")
    for path in sorted(missing):
        print(f"Unindexed draft: {path}", file=sys.stderr)
    if args.command == "review":
        require(not missing, "Check unindexed research PDFs before review")
        return review(data, args.work_id)
    records = locked_works(data)
    count = sum(len(w["hexagon"]["versions"]) for w in records)
    print(f"OK: {len(data['works'])} entries, {len(records)} locked works, {count} archived versions")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (KeyError, ValueError, TypeError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Catalogue check failed: {exc}")
