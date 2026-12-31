"""Regression tests for the catalogue and archive. Run as python3 -B tools/test_catalog.py."""
import contextlib
import copy
import io
from pathlib import Path
import re
import shutil
import tempfile
import unittest
from unittest.mock import patch

import catalog as c


def record(data, key):
    return next(w for w in data["works"] if w["id"] == key)


class CatalogueTests(unittest.TestCase):
    def setUp(self):
        self.base = c.parse((c.ROOT / c.REGISTRY).read_text(encoding="utf-8"))
        self.data = copy.deepcopy(self.base)
        self.paper = record(self.data, "sun-sparse")
        self.lock = self.paper["hexagon"]

    def test_consistent(self):
        c.verify(self.data, self.base)
        c.sync_pages(self.data)

    def test_links(self):
        pages = c.pages(self.data)
        for filename in ("README.md", "CONTRIBUTING.md", "AGENTS.md"):
            pages[filename] = (c.ROOT / filename).read_text(encoding="utf-8")
        for filename, content in pages.items():
            for url in re.findall(r"\]\(([^)\n ]+)\)", content):
                if url.startswith(("https:", "http:", "#", "mailto:")):
                    continue
                target = (c.ROOT / filename).parent / url.split("#")[0]
                self.assertTrue(target.exists(), f"{filename} -> {url}")

    def test_cannot_remove_or_unlock(self):
        self.paper["status"] = "research"
        with self.assertRaisesRegex(ValueError, "unlocked"):
            c.verify(self.data, self.base)
        self.data["works"].remove(self.paper)
        with self.assertRaisesRegex(ValueError, "removed"):
            c.verify(self.data, self.base)

    def test_cannot_rewrite_version_or_time(self):
        self.lock["versions"][0]["sha256"]["record.json"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "archived versions"):
            c.verify(self.data, self.base)
        self.paper["committed_at"] = "2000-01-01T00:00:00Z"
        with self.assertRaisesRegex(ValueError, "committed_at"):
            c.verify(self.data, self.base)

    def test_cannot_remove_protection(self):
        self.lock["protected_sha256"].popitem()
        with self.assertRaisesRegex(ValueError, "changed lock"):
            c.verify(self.data, self.base)

    def test_changed_files_and_falsified_hash(self):
        # Alter independent copies only. The repository files are never written.
        for name in ("publications/2612.08065/v2/paper.pdf", self.paper["path"]):
            with self.subTest(path=name), tempfile.TemporaryDirectory() as tmp:
                altered = Path(tmp) / "copy"
                shutil.copyfile(c.ROOT / name, altered)
                with altered.open("ab") as f:
                    f.write(b"changed")
                original = c.local
                with patch.object(c, "local", side_effect=lambda n: altered if n == name else original(n)):
                    with self.assertRaisesRegex(ValueError, "digest mismatch|Frozen research"):
                        c.verify(self.data, self.base)
                    if name == self.paper["path"]:
                        self.lock["protected_sha256"][name] = c.digest(altered)
                        with self.assertRaisesRegex(ValueError, "changed lock"):
                            c.verify(self.data, self.base)

    def test_duplicate_file_under_new_name(self):
        draft = record(self.data, "primitive")
        draft["pinned_sha256"] = self.lock["versions"][0]["sha256"]["paper.pdf"]
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            c.verify(self.data, self.base)

    def test_duplicate_title_claim_id_and_json_key(self):
        for field in ("title", "scope", "id"):
            data = copy.deepcopy(self.base)
            value = self.paper[field]
            record(data, "primitive")[field] = value if field == "id" else "  " + value.upper() + "!"
            with self.assertRaisesRegex(ValueError, "Duplicate|repeated"):
                c.verify(data, self.base)
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            c.parse('{"works": [], "works": []}')

    def test_superseded_notes_preserve_provenance(self):
        old = record(self.data, "inverse-grid53")
        old["superseded_by"] = "inverse-parity"
        c.verify(self.data, self.base)
        page = c.pages(self.data)["topics/collatz/README.md"]
        self.assertNotIn(old["title"], page)
        self.assertIn("First Git", page)
        old["superseded_by"] = old["id"]
        with self.assertRaisesRegex(ValueError, "supersession"):
            c.verify(self.data, self.base)

    def test_revising_work_cannot_reset_first_date(self):
        record(self.data, "inverse-parity")["committed_at"] = "2000-01-01T00:00:00Z"
        with self.assertRaisesRegex(ValueError, "committed_at"):
            c.verify(self.data, self.base)

    def test_research_edition_points_to_latest_and_preserves_history(self):
        w = record(self.data, "square-packing-symmetry")
        page = c.pages(self.data)["topics/discrete-geometry/README.md"]
        self.assertIn(w["editions"][-1]["path"], page)
        self.assertNotIn(w["path"], page)
        self.assertIn(w["first_path_commit"], page)
        w["editions"] = []
        with self.assertRaisesRegex(ValueError, "edition history"):
            c.verify(self.data, self.base)

    def test_research_edition_digest_and_founding_path_cannot_change(self):
        w = record(self.data, "square-packing-symmetry")
        ed = w["editions"][-1]
        original = ed["sha256"][ed["path"]]
        ed["sha256"][ed["path"]] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Edition digest mismatch"):
            c.verify(self.data)
        ed["sha256"][ed["path"]] = original
        w["path"] = ed["path"]
        with self.assertRaisesRegex(ValueError, "founding path|frozen field path"):
            c.verify(self.data, self.base)

    def test_historical_credit_only_baseline(self):
        w = record(self.data, "fourier-submatrix-rank")
        c.check_history(w)
        before = copy.deepcopy(self.data)
        w["founding_credit_commit"] = w["first_path_commit"]
        with self.assertRaisesRegex(ValueError, "founding credit baseline"):
            c.verify(self.data, before)
        with self.assertRaisesRegex(ValueError, "not credit-only"):
            c.check_history(w)
        w = record(before, "fourier-submatrix-rank")
        w["founding_credit_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Founding credit digest mismatch"):
            c.verify(before)

    def test_stale_page(self):
        self.data["topics"]["consensus"]["guide"] += " Updated."
        with self.assertRaisesRegex(ValueError, "Stale page"):
            c.sync_pages(self.data)

    def test_review_holds_locked_and_unreviewed_work(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(c.review(self.data, "sun-sparse"), 1)
            self.assertEqual(c.review(self.data, "primitive"), 1)

    def test_ready_requires_review_for_this_file_and_prior_work(self):
        w = record(self.data, "primitive")
        w["status"] = "ready"
        with self.assertRaisesRegex(ValueError, "Unreviewed"):
            c.verify(self.data, self.base)
        w["review"] = dict(delta="Example new theorem", history_checked=True,
                           sha256=w["pinned_sha256"], compared=[])
        with self.assertRaisesRegex(ValueError, "Missing comparison"):
            c.verify(self.data, self.base)
        w["review"]["compared"] = list(c.required_comparisons(w, self.data["works"]))
        c.verify(self.data, self.base)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(c.review(self.data, "primitive"), 0)


if __name__ == "__main__":
    unittest.main()
