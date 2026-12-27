"""Finite arithmetic checks for Adaptive observations and prime starts.

Python 3.9+, standard library. All asserted identities use integers or
fractions. These checks are independent of the limiting estimates.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def trajectory(x, q):
    bits = []
    for _ in range(q):
        bit = x % 2
        bits.append(bit)
        x = (3 * x + 1 if bit else x) // 2
    return tuple(bits), x


def affine(bits):
    """Return a, b, c for the word x -> (a*x+b)/c."""
    a, b, c = 1, 0, 1
    for bit in bits:
        if bit:
            a, b = 3 * a, 3 * b + c
        c *= 2
    return a, b, c


def ceil_frac(x):
    return -(-x.numerator // x.denominator)


def residue_images():
    checked = 0
    for q in range(1, 8):
        for m in (1, 3, 5, 9, 15, 27):
            step = (2**q) * m
            seen = set()
            for x in range(1, step + 1):
                w, y = trajectory(x, q)
                j = sum(w)
                a, b, c = affine(w)
                assert a == 3**j and c == 2**q and 0 <= b <= c * a
                assert c * y == a * x + b
                assert trajectory(x + step, q) == (w, y + a * m)
                r = ((a * (x % m) + b) * pow(c, -1, a * m)) % (a * m)
                assert y % (a * m) == r
                seen.add((w, x % m))
                checked += 1
            assert len(seen) == step
    return checked


def gap_totals():
    checked = 0
    for q in range(1, 10):
        actual = Counter()
        from_gaps = Counter()
        for w in product((0, 1), repeat=q):
            j = sum(w)
            a, b, c = affine(w)
            actual[j, F(b, c)] += F(1, 2**q)
        for j in range(q + 1):
            for ends in combinations(range(1, q + 1), j):
                y = sum((F(3**i, 2**d) for i, d in enumerate(ends)), F(0))
                last = ends[-1] if j else 0
                from_gaps[j, y] += F(1, 2**last) * F(1, 2**(q - last))
                checked += 1
        assert actual == from_gaps
    return checked


def uniform_trits():
    k = 4
    Q = 3**k
    checked = 0
    for q in range(1, 6):
        for w in product((0, 1), repeat=q):
            a, b, c = affine(w)
            for r in range(3):
                if r + sum(w) > k:
                    continue
                modulus = Q * a
                inv = pow(c, -1, modulus)
                for prefix in range(3**r):
                    outputs = Counter(
                        (inv * (a * z + b)) % modulus
                        for z in range(prefix, Q, 3**r)
                    )
                    by_low = Counter()
                    for y, count in outputs.items():
                        by_low[y % Q] += count
                    lifted = Counter(
                        {y + j * Q: F(count, a)
                         for y, count in by_low.items() for j in range(a)}
                    )
                    assert lifted == outputs
                    checked += 1
    return checked


def record(w):
    """A finite adaptive rule with unreported counts between boundaries."""
    s = j = 0
    out = []
    while s + 3 <= len(w) and not (s >= 5 and j % 4 == 3):
        q = 2 + j % 2
        p = int(s > 0 and j % 3 == 1)
        j += sum(w[s:s + q])
        out.append((s, w[s:s + p], j))
        s += q
    return tuple(out), s


def adaptive_crt():
    checked = 0
    q = 10
    reference = Counter(record(w) for w in product((0, 1), repeat=q))
    for m in (1, 3, 5, 7, 9):
        for residue in range(m):
            start = 117 + (residue - 117) % m
            samples = range(start, start + m * 2**q, m)
            assert Counter(record(trajectory(x, q)[0]) for x in samples) == reference
            checked += 1
    return checked


def terminal_shift():
    """Direct evaluation and exact conditional affine-image kernel."""
    checked = 0
    for start in (1, 206, 10003):
        for width in (113, 825):
            for residue in range(3):
                for q in (2, 3, 5):
                    direct = Counter()
                    for x in range(start, start + width):
                        if x % 3 == residue:
                            w, y = trajectory(x, q)
                            v, z = trajectory(y, 3)
                            direct[w[:1], sum(w), sum(w) + sum(v), z] += 1
                    pieces = Counter()
                    for w in product((0, 1), repeat=q):
                        a, b, c = affine(w)
                        m = 3 * a
                        r = ((a * residue + b) * pow(c, -1, m)) % m
                        lo = ceil_frac(F(a * start + b, c))
                        hi = ceil_frac(F(a * (start + width) + b, c))
                        lo0 = ceil_frac(F(a * start, c))
                        hi0 = ceil_frac(F(a * (start + width), c))
                        exact = set(range(lo + (r - lo) % m, hi, m))
                        recentered = set(range(lo0 + (r - lo0) % m, hi0, m))
                        assert len(exact ^ recentered) <= 2
                        for y in exact:
                            v, z = trajectory(y, 3)
                            pieces[w[:1], sum(w), sum(w) + sum(v), z] += 1
                        checked += 1
                    assert direct == pieces
    return checked


def folded_profile():
    """Compare every Fourier coefficient in the binary folding identity."""
    checked = 0
    for m in (1, 3, 9):
        for q in range(1, 5):
            b = 2**q
            width = 201 + 8 * q
            L = F(width, m)
            weights = [F(2 * (r + 1), m * (m + 1)) for r in range(m)]
            unfolded = defaultdict(int)
            direct = defaultdict(int)
            for r in range(m):
                coeffs = {}
                grouped = defaultdict(dict)
                for x in range(width + (r - width) % m, 2 * width, m):
                    w, y = trajectory(x, q)
                    val = (7 * y + 2 * sum(w)) % 9 - 4
                    coeffs[(x - r) // m] = val
                    grouped[w][y // (m * 3**sum(w))] = val
                for i, v in coeffs.items():
                    for j, u in coeffs.items():
                        if (i - j) % b == 0:
                            unfolded[(i - j) // b] += weights[r] * b * u * v
                for data in grouped.values():
                    for i, v in data.items():
                        for j, u in data.items():
                            direct[i - j] += weights[r] / b * u * v
            for index in set(unfolded) | set(direct):
                assert unfolded[index] / L**2 == direct[index] / (L / b)**2
                checked += 1
    return checked


def centered(value, m):
    return (value + m // 2) % m - m // 2


def sparse_carries():
    checked = 0
    for M in range(3, 8):
        for A in range(-(3**M // 2), 3**M // 2 + 1):
            if A % 3 == 0:
                continue
            theta = F(A, 3**M)
            star = max(2, (abs(A) & -abs(A)).bit_length())
            for b in range(2, 11):
                m = 3**(M - 2)
                next_A = centered(A * pow(2**b, -1, m), m)
                next_theta = F(next_A, m)
                d = (2**b * next_A - A) // m
                assert d == 2**b * next_theta - 9 * theta
                if abs(theta) <= F(1, 18):
                    if b < star:
                        assert d == 0
                    if b == star:
                        assert d != 0 and abs(next_theta) >= F(1, 8)
                checked += 1
    return checked


def bridge_flip():
    checked = 0
    for t in range(1, 9):
        for old in range(t + 1):
            for new in range(t + 1):
                dest = Counter()
                for positions in combinations(range(t), old):
                    source = frozenset(positions)
                    choices = source if new < old else set(range(t)) - source
                    for changes in combinations(choices, abs(old - new)):
                        dest[source ^ set(changes)] += 1
                assert len(dest) == comb(t, new)
                assert len(set(dest.values())) == 1
                checked += 1
    return checked


if __name__ == "__main__":
    for function in (residue_images, gap_totals, uniform_trits, adaptive_crt,
                     terminal_shift, folded_profile, sparse_carries, bridge_flip):
        print(f"{function.__name__} {function()}")
