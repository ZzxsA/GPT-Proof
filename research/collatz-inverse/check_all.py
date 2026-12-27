"""Verify release digests and rerun the accompanying finite tests with Python 3.10+."""
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def finite_tests(directory):
    expected = (directory / "checks.txt").read_text(encoding="utf8").splitlines()
    commands = [s[10:] for s in expected if s.startswith("$ python3 ")]
    if sorted(commands) != sorted(p.name for p in directory.glob("*.py")) or not commands:
        raise RuntimeError(f"Unexpected script list in {directory.name}")
    observed = []
    for name in commands:
        print(f"{directory.name}/{name}", flush=True)
        result = subprocess.run([sys.executable, "-I", name], env={**os.environ, "PYTHONOPTIMIZE": ""},
                                cwd=directory, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        observed += ["$ python3 " + name, *result.stdout.rstrip("\n").splitlines(), ""]
    observed.pop()
    if observed == expected:
        return
    if directory.name == "caps" and len(observed) == len(expected):
        start = expected.index("Spectral check (finite truncation only)") + 2
        if observed[:start] == expected[:start]:
            from math import isclose
            for pred, val in zip(expected[start:], observed[start:]):
                r, s = pred.split(), val.split()
                if r[:2] != s[:2] or len(s) != len(r) or any(
                    not isclose(float(a), float(b), rel_tol=1e-6, abs_tol=1e-8)
                    for a, b in zip(r[2:], s[2:])):
                    break
            else:
                return
    raise RuntimeError(f"Output changed in {directory.name}. Compare with checks.txt.")


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise RuntimeError("Use Python 3.10+ with assertions enabled.")
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf8")
    for entry in manifest.splitlines():
        digest, name = entry.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError("Digest mismatch for " + name)
    print("Release digests verified.", flush=True)
    for log in sorted(ROOT.glob("*/checks.txt")):
        finite_tests(log.parent)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
