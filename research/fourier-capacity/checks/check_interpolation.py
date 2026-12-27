#!/usr/bin/env python3
"""Verify the reduced interpolation instances in Appendix B, in a prime field.

A full-rank minor over the prime field witnesses a nonzero cyclotomic
minor. The complex upper bounds come from the digit factorization (8.7).
The three families are tested separately, with no batch or margin hypotheses.
"""
from collections import Counter
from math import isqrt

P = 998244353
# Case, K, H, m, r_0, b, predicted late rank on Y.
EXAMPLES = (
    ("A", 1024, 256, 8, 13, 2, 2),
    ("A", 2048, 512, 16, 29, 2, 2),
    ("B", 1024, 128, 8, 47, 6, 6),
    ("B", 2048, 64, 16, 39, 3, 3),
    ("I", 1024, 2048, 32, 15, 1, 1),
    ("I", 2048, 2048, 32, 32, 1, 1),
    ("I", 4096, 2048, 32, 57, 2, 2),
    ("II", 1024, 256, 8, 46, 6, 6),
    ("II", 1024, 512, 16, 31, 2, 2),
    ("II", 4096, 2048, 32, 61, 2, 2),
    ("III", 512, 64, 8, 31, 1, 4),
    ("III", 1024, 16, 8, 73, 2, 10),
    ("III", 2048, 32, 16, 55, 1, 7),
)


def rank(rows, labels, D):
    """Incremental column elimination at a primitive D-th root."""
    assert D & (D - 1) == 0 and (P - 1) % D == 0
    root = pow(3, (P - 1) // D, P)
    assert pow(root, D, P) == 1 and pow(root, D // 2, P) == P - 1
    pivots = {}
    for x in labels:
        assert 0 <= x < D
        col = [pow(root, x * y % D, P) for y in rows]
        for i, vector in pivots.items():
            if col[i]:
                mult = col[i]
                col = [(a - mult * b) % P for a, b in zip(col, vector)]
        if any(col):
            i = next(i for i, value in enumerate(col) if value)
            inverse = pow(col[i], -1, P)
            pivots[i] = [(a * inverse) % P for a in col]
        if len(pivots) == len(rows):
            break
    return len(pivots)


def check(case, K, H, m, r0, b, expected):
    D = K * H
    d = 32 if case in ("A", "I") else m
    W = K // m
    R = W // d
    u = (r0 + R - 1) // R
    # Coordinates of the early representatives, one row per d-fibre.
    if case in ("A", "B"):
        M = K
        Y = [H * h for h in range(r0)]
    else:
        M = W if case == "III" else m * K
        Y = [(H // m) * (h // R) + (D // W) * (h % R) for h in range(r0)]
    g = D // M
    occupied = {y % g for y in Y}
    assert len(occupied) == (u if case == "III" else 1)
    if case == "III":
        d0 = min(r0, g // 2)
        indices = [i for i in range(g) if i not in occupied][:d0]
    else:
        d0 = m
        step = g // (2 * m) if case in ("I", "A") else 1
        indices = [i * step for i in range(1, m + 1)]
    assert b == (r0 + d0 - 1) // d0
    C = [indices[h // b] + g * (h % b) for h in range(r0)]
    assert len({y % (D // d) for y in Y + C}) == 2 * r0
    assert d0 + len(occupied) <= g
    for z in (0, d - 1):
        def spanning_labels(rows, high):
            # For each residue modulo K, the first t lifts suffice on
            # rows meeting t distinct K-cosets (Vandermonde in xi).
            cosets = Counter(y % H for y in rows)
            stop = R if high and case not in ("A", "B") else K // (2 * d)
            assert max(cosets.values()) <= stop
            offset = K // 2 if high else 0
            for j in range(max(cosets.values())):
                for xi in range(len(cosets)):
                    yield z + d * j + offset + K * xi

        late = [z + d * ell + M * xi for ell in range(b)
                for xi in range(d0 + len(occupied))]
        result = (rank(Y, spanning_labels(Y, True), D),
                  rank(Y + C, spanning_labels(Y + C, False), D),
                  rank(Y, late, D), rank(Y + C, late, D))
        assert result == (r0, 2 * r0, expected, r0 + expected), (case, K, z, result)
    print(case, K, H, m, r0, b, *result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all assertions.")
    assert all(P % d for d in range(2, isqrt(P) + 1))
    print("Case K H m r0 b high(Y) low(Y+C) late(Y) late(Y+C)")
    for example in EXAMPLES:
        check(*example)
    print("All 13 examples passed at both residues.")
