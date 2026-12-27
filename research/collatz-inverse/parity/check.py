#!/usr/bin/env python3
"""Finite diagnostics for One parity at the critical Collatz time.

Standard library only. Run with Python 3.10+ and assertions enabled.
These checks do not establish any asymptotic or settle convergence.
"""
from fractions import Fraction
from math import exp, floor, isclose, log, log1p, sqrt


A = log(2)
B = log(3)
H = A / 8
MU = A - B / 2
LIMIT = 16_384


def phase(s):
    return (1.5 * B) * exp(-(s % B))


def exact_cut(x):
    """Maximize 2^(7j)/3^(8J_j) up to first arrival at 1."""
    states = [x]
    odd_count = [0]
    k = 0
    while states[-1] != 1:
        assert len(states) < 5000, ("outside finite test range", x)
        y = states[-1]
        odd = y % 2
        states.append((3 * y + 1 if odd else y) // 2)
        odd_count.append(odd_count[-1] + odd)
        j = len(states) - 1
        if (1 << (7 * (j - k))) > 3 ** (8 * (odd_count[j] - odd_count[k])):
            k = j
    return k, states, odd_count


def cut_check(x):
    k, states, odd = exact_cut(x)
    y = states[k]
    # Check the record on its own and then recover the inverse gaps.
    for j in range(1, len(states) - k):
        assert (1 << (7*j)) < 3 ** (8 * (odd[k+j] - odd[k]))
    positions = [i for i in range(1, k + 1) if states[k - i] % 2]
    s, z, numerator, three = 0, y, 0, 1
    for i, distance in enumerate(positions, 1):
        g = distance - s
        numerator = (numerator << g) + three
        three *= 3
        s = distance
        assert (1 << (7*s)) > three ** 8
        z, rem = divmod((z << g) - 1, 3)
        assert rem == 0 and z == states[k - s] and z > 1
        assert z * three + numerator == y << s
    v = k - s
    assert z << v == x
    # Check every backwards distance, including the initial even run.
    support = set(positions)
    assert all((states[r] % 2 == 1) == (k-r in support) for r in range(k))
    assert len(positions) == odd[k]
    den = y << s
    e = log(den / (den - numerator))
    assert isclose(k * A - B * odd[k] - e, log(x / y), abs_tol=1e-12)
    # Exact shell selection, avoiding floating-point endpoint decisions.
    x0 = 1 << (x.bit_length() - 1)
    ratio = Fraction((den - numerator) << v, x0 * three)
    assert ratio == Fraction(x, x0)
    assert 1 <= ratio < 3
    assert 3 * ratio >= 3 and ratio / 3 < 1
    return k, len(positions), v, len(states) - 1


def branch_check():
    assert 1 + 1 / (exp(H) - 1) < 13
    count = 0
    for y in range(1, 9001):
        if y % 3 == 0:
            continue
        candidates = [g for g in range(6, 12) if (y << g) % 9 == 4]
        assert len(candidates) == 1
        g, = candidates
        delta = 1 / (y << g)
        assert delta <= 1/64
        for j in (g, g + 6):
            z = ((y << j) - 1) // 3
            assert 3 * z == (y << j) - 1 and z % 3 == 1 and z > y
            lo = -log1p(-1 / (y << j))
            hi = -log1p(-13 / (y << j))
            if j == g:
                assert delta <= lo < hi <= 17 * delta
            else:
                assert 0 <= lo < hi <= delta / 4
        threshold = B - A
        for s in (threshold - 3 * delta/4, threshold - delta/2):
            low_phase = s + delta/4
            high_phase = s + delta
            assert 0 < low_phase < threshold < high_phase < s + 17 * delta < B
            assert phase(low_phase) - B > delta/5
            assert B - phase(high_phase) > delta/5
        count += 1
    return count


def phase_check():
    scale = 1 << 17
    u0 = B - A
    z2 = B * sqrt(15) / 4
    assert isclose(log(5*B/(4*z2)) + log(9*B/(8*z2)), u0)
    assert isclose(phase(u0), B)
    single, pair = [], []
    for j in range(scale):
        s = (j + 0.5) * (B/scale)
        one = phase(s)
        two = (one + phase(s-A)) / 2
        formula = 5*B/4 * exp(-s) if s < A else 9*B/8 * exp(A-s)
        assert isclose(two, formula, abs_tol=1e-12)
        assert isclose(sum(exp(-s-k*B) for k in range(7)),
                       one / B * (1 - 3**(-7)), abs_tol=1e-12)
        single.append(one)
        pair.append(two)
    m = floor(scale * A / B)
    targets = (0.5, sqrt(15)/2 - 11/8)
    for values, threshold, target in zip((single, pair), (B, z2), targets):
        assert abs(sum(values)/scale - 1) < 5/scale
        assert abs(sum(v < threshold for v in values) - m) <= 3
        assert abs(sum(sorted(values)[:m])/scale - target) < 5/scale
    assert 1/2 < targets[1] < 0.57 < A / log(10/3)
    return scale


def residue_check():
    for modulus in range(4, 301):
        if modulus == 5:
            continue
        allowed = {(1, 1, 2), (2, 0, 1)}
        transitions = {
            (x, odd, y)
            for x in (1, 2) for odd in (0, 1) for y in (1, 2)
            if ((3 * x + 1 if odd else x) - 2 * y) % modulus == 0
        }
        assert transitions == allowed
    for n in range(1, 16_385):
        successor = (3 * n + 1 if n & 1 else n) // 2
        assert (n % 4 in (1, 2)) == (n % 2 != successor % 2)
    assert A / log(16/5) > 7/12
    for d in (1, 3):
        assert ((4/3)**(1/d)-1)/2 <= 1/(6*d) + 1e-14
    # Exact endpoint identity for all affine words through length 13.
    tested = 0
    for length in range(1, 14):
        for w in range(1 << length):
            for z in (1, 2):
                numerator = z
                legal = True
                for i in range(length):
                    odd = (w >> i) & 1
                    legal &= ((numerator >> i) & 1) == odd
                    if odd:
                        numerator = 3 * numerator + (1 << i)
                assert (numerator == z << length) == (legal and length % 2 == 0)
                tested += 1
    return tested


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    records = [cut_check(i) for i in range(1, LIMIT + 1)]
    print(f"{LIMIT} forward paths and inverse decompositions")
    print(f"{sum(r[0] for r in records)} pre-cut parities checked")
    print(f"{sum(r[1] for r in records)} inverse gaps checked")
    print(f"{sum(not r[1] for r in records)} empty gap words")
    print(f"{branch_check()} unit roots in the offset test")
    print(f"{phase_check()} quadrature points in the rearrangement test")
    print(f"{residue_check()} affine words and endpoints checked")
    print("All finite diagnostics passed.")


if __name__ == "__main__":
    main()
