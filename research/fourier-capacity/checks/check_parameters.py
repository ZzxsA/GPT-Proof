#!/usr/bin/env python3
"""Exact parameter and register checks for the Fourier read-count constructions.

Run with Python 3, without -O. Only the standard library is used. These tests
verify finite instances of the inequalities and the placement of batches.
They do not instantiate the large transforms or infer ranks numerically.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from typing import NamedTuple


BREAKS = (Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2), Q(3, 5), Q(2, 3), Q(3, 4))
FIXED_FACTOR = 2**19
INTERVAL_FACTOR = 2**20   # allows even rounding in the fallback


def ceil_div(x, y):
    return (x + y - 1) // y


def dyadic_ceiling(x):
    assert x >= 1
    return 1 << (x - 1).bit_length()


@lru_cache(maxsize=None)
def power_floor(D, exponent):
    """Floor of D**(p/q) by comparing integers, including at exact powers."""
    p, q = exponent.numerator, exponent.denominator
    target = D**p
    lo, hi = 0, D + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**q <= target:
            lo = mid
        else:
            hi = mid
    return lo


def check_gap():
    """Check the gap on every affine piece, including inactive crossings."""
    # Each line is represented by (slope, intercept) in the exponent of M.
    lines = [(Q(0), Q(0)), (Q(2), Q(-1)), (Q(1, 2), Q(0)),
             (Q(3, 2), Q(-1, 2)), (Q(4, 3), Q(-1, 3)), (Q(2, 3), Q(0))]
    points = {Q(0), Q(1)}
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            z = (d - b) / (a - c)
            if 0 <= z <= 1:
                points.add(z)
    nodes = (Q(0),) + BREAKS + (Q(1),)
    values = (0, 0, Q(1, 9), Q(1, 10), 0, Q(1, 10), Q(1, 9), 0, 0)
    assert set(nodes) <= points
    for z in sorted(points):
        zero, quad, root, three, four, two = (a * z + b for a, b in lines)
        A = max(zero, quad, min(root, three))
        B = max(zero, quad, min(root, four), min(two, three))
        for i, (x, y) in enumerate(zip(nodes, nodes[1:])):
            if x <= z <= y:
                gap = values[i] + (z - x) * (values[i + 1] - values[i]) / (y - x)
                assert B - A == gap
        assert 0 <= B - A <= Q(1, 9)
        assert (B - A == Q(1, 9)) == (z in (Q(1, 3), Q(2, 3)))
    print("Exponent gap: verified at", len(points), "affine subdivision nodes")


def scaled_sixth(D, s, interval):
    """(D*A(D,s))**6 or (D*B(D,s))**6, clearing all roots exactly."""
    root, three = D**6 * s**3, D**3 * s**9
    if interval:
        return max(D**6, s**12, min(root, three))
    return max(D**6, s**12, min(root, D**4 * s**8), min(D**6 * s**4, three))


def parameters(D, s, H, interval):
    """Table 2, with m=0 denoting the fallback. Here s denotes s_*."""
    if interval:
        case = 'A' if s**2 <= D else 'B'
    elif s**5 <= D**2:
        case = 'I'
    elif s**5 <= D**3:
        case = 'II'
    else:
        case = 'III'

    def allowed(m):
        if case == 'A':
            return s >= 32*m and H >= 256*m*m
        if case == 'B':
            return s >= m*m and H >= 128*m
        if case == 'I':
            return s >= 32*m and H >= 256*m**3
        if case == 'II':
            return s >= m*m and H >= 64*m*m
        return s >= m**3 and H >= 128*m

    m = 256
    if not allowed(m):
        return 'fallback', 0
    while allowed(2*m):
        m *= 2
    return case, m


class Copy(NamedTuple):
    case: str
    length: int
    s0: int
    a: int
    K0: int
    K1: int
    excess: int


def check_copy(D, s, interval, offset=None):
    """Verify one copy at target displacement s_* = s.

    For ordinary interval/fixed copies T has size 0/s0, respectively.
    For the local theorem, offset = L-D. Its left endpoint uses A or B,
    while the general upper bound on the whole band uses I, II or III.
    """
    assert D >= 1024 and dyadic_ceiling(D) == D and 1 <= s <= D // 1024
    if interval:
        assert D >= 2048
    if offset is not None:
        assert offset % 2 == 0 and abs(offset) <= s
        if interval:
            assert offset == -2*(s // 2)

    K = dyadic_ceiling(2*s)
    H = D // K
    assert 2*s <= K < 4*s and H*K == D
    case, m = parameters(D, s, H, interval)
    d = (32 if case in ('A', 'I') else m) if m else 1
    s0 = d * ceil_div(s, d)
    if not m and interval and offset is None:
        s0 = 2 * ceil_div(s, 2)
    tau = (0 if interval else s0) if offset is None else s0 + offset
    length, a = D - s0 + tau, s0 - s + 1
    assert 0 <= tau <= 2*s0 and D + tau < 2*D
    if m or offset is not None:
        assert 2*s0 <= K  # the ordinary even fallback can round s=1 up to 2
    assert s <= s0 <= min(2*s, D // 1024)
    assert 1 <= a <= s0 and length % 2 == 0

    if not m:
        # Section 8.2, with the actual second-block row count.
        excess = 4*s0
        K1 = D // 2 - excess + tau
        K0 = K1 + s0
        assert a <= 2 and excess <= min(7*D // 32, D // 128)
    else:
        W, r0 = K // m, s0 // d
        R = W // d
        assert 32 <= d <= W and d % 32 == W % d == 0
        assert W*m == K and H >= 128*m and a <= d and r0 <= m*R
        assert (K // 2) % d == (D // 1024) % d == 0
        # Fibre counts, available indices and the rank overhead of (9.3).
        u = ceil_div(r0, R)
        assert 1 <= u <= m
        if case == 'III':
            g = m*H
            d0, u0 = min(r0, g // 2), u
            b = ceil_div(r0, d0)
            assert W >= 2*m*m and m*m*b <= W
            assert R + m*b <= K // (2*d)
        else:
            Mprime = K if interval else m*K
            g = D // Mprime
            d0, u0 = m, 1
            b = ceil_div(r0, d0)
            assert max(r0 if interval else R, b) <= K // (2*d)
        assert 1 <= b <= R and d0*b >= r0 and d0 + u0 <= g
        assert d*u0*b <= W

        # The main-block ranks differ by at most W from the Q-components
        # in cases A and I. In the other cases they use only Q.
        if case in ('A', 'I'):
            q, extra = s0 // 2, W
            assert g % (2*m) == 0 and g // (2*m) >= 128*m
            assert Mprime // d - b >= W
            assert q + 10*W <= W * (g // (2*m))
            assert max(q + 10*W, s0 // 2) <= D // 128
        else:
            q, extra = s0 // 2 - r0, 0
            gamma_num = m // 2 + 1
            if case == 'B':
                assert D // m - gamma_num*r0 >= 10*W
                assert gamma_num * (D // (2*m)) - D // m >= q
            else:
                assert gamma_num * (K // (2*m)) - W >= ceil_div(q, H)
                assert (m - gamma_num) * (W // m) * H >= 10*W
            assert D // m + q <= D // 128 and ceil_div(q, H) <= W

        # Bounds on T in (9.4), (9.5) and the local variant. The extra d
        # covers one partially used fibre. Integer ranks allow rounding down.
        if interval:
            assert tau <= d
            tv = tu = tau
        else:
            loss = d if offset is not None else 0
            if case == 'I':
                tv = tu = tau // 2 + W // 2 + loss
            else:
                tv = ((m // 2 - 1) * tau) // m + W + loss
                tu = tv + ceil_div(q, H)

        # Substitute into (8.2) and (8.3) before simplifying the margins.
        K0 = D // 2 - 10*W - s0 + (s0 - q) + extra + tv
        K1 = D // 2 + q - 10*W - 2*s0 + 2*(s0 - q) + extra + tu
        excess = 11*W
        assert D // 2 + excess + q <= D

    # Remaining hypotheses and savings in Lemma 7.4.
    cap = length // 2
    assert abs(length - D) <= D // 1024 and K0 <= cap - 1 and K1 + a <= cap
    assert (18*D // 32 - 2*s0) > cap and 18*D // 32 < length - s0
    assert length - (D // 2 - 11*D // 1024) - 22*D // 1024 <= cap
    factor = INTERVAL_FACTOR if interval else FIXED_FACTOR
    assert (D * excess)**6 <= factor**6 * scaled_sixth(D, s, interval)
    return Copy(case, length, s0, a, K0, K1, excess)


def edges(h, exhaustive):
    """Common transitions and endpoints. The local grid uses exactly these."""
    D = 1 << h
    upper = D // 1024
    if h <= exhaustive:
        return range(1, upper + 1)
    tests = {1, upper - 1, upper}
    for exponent in BREAKS:
        mid = power_floor(D, exponent)
        tests.update(s for s in range(mid - 2, mid + 3) if 1 <= s <= upper)
    return sorted(tests)


def single_grid(interval):
    counts = Counter()
    for h in range(11 if interval else 10, 201):
        D = 1 << h
        tests = set(edges(h, 20))
        if h > 20:
            # Include the two sides of every change of K, and the adjacent
            # integer. K and the permitted dyadic m change at powers of two.
            for i in range(h - 9):
                t = 1 << i
                tests.update(x for x in (t - 1, t, t + 1) if 1 <= x <= D // 1024)
        for s in sorted(tests):
            counts[check_copy(D, s, interval).case] += 1
    print("Interval" if interval else "Fixed", "single copies:", sum(counts.values()), dict(counts))


def local_grid():
    # Exhaust all even offsets through 2**18. At larger sizes use both
    # endpoints, zero, and both rounded half-radius offsets. The endpoint
    # construction is checked separately, even when the offsets coincide.
    counts = Counter()
    for h in range(11, 201):
        D = 1 << h
        for s in edges(h, 18):
            endpoint = 2*(s // 2)
            left = check_copy(D, s, True, -endpoint)
            counts['endpoint ' + left.case] += 1
            half = 2*(s // 4)
            offsets = (range(-endpoint, endpoint + 1, 2) if h <= 18
                       else sorted({-endpoint, -half, 0, half, endpoint}))
            for b in offsets:
                band = check_copy(D, s, False, b)
                counts['band ' + band.case] += 1
    assert sum(counts.values()) == 84212
    print("Local-capacity checks:", sum(counts.values()), dict(counts))


def placement(M, n, D, k, s, delta):
    """Combined slots, record indices, free preliminary output and (10.2)."""
    assert n >= 2*M and n % D == 0 and k*D < n
    s_star = ceil_div(s, k)
    copy = check_copy(D, s_star, True)
    L = k * copy.length
    assert M <= L <= (1 + delta)*M and L % 2 == 0
    assert s < L and L + s <= k*D
    late_count = k*copy.s0
    after_x = late_count - s + 1
    assert 1 <= after_x <= k*copy.a
    assert k*copy.K0 + 1 <= L // 2 and k*copy.K1 + after_x <= L // 2
    # Batches X and E, when present, precede records s and L+1.
    assert late_count - after_x + 1 == s <= late_count < L
    assert s + 1 <= L + 1 <= s + L <= L + late_count
    assert k*D - (L + s) == late_count - s
    # At most n/D original inputs per label, independent of k.
    assert L * copy.excess <= k*D * copy.excess
    return L, copy.excess


def interval_grid():
    counts = Counter()
    for h in range(26, 201):
        n = 1 << (h + 1)
        for M in (1 << h, (1 << h) - 1):
            for delta in (Q(2), Q(1), Q(1, 2), Q(1, 5), Q(1, 16), Q(1, 256)):
                delta0 = min(delta, Q(1))
                low = delta0*M / 16
                D = dyadic_ceiling(ceil_div(low.numerator, low.denominator))
                target = (1 + delta0 / 2)*M / D
                k = ceil_div(target.numerator, target.denominator)
                assert low <= D < 2*low and k*D < (1 + 5*delta0 / 8)*M < 2*M
                # Include very short shifts, exact k-boundaries, and cases
                # where the final division leaves one or k-1 positions.
                limit = min(k*(D // 1024), int(delta0*M / 8))
                anchors = [1, k, 2*k, limit]
                anchors.extend(power_floor(M, z) for z in BREAKS)
                tests = {x + i for x in anchors for i in (-1, 0, 1)
                         if 1 <= x + i <= limit}
                for s in sorted(tests):
                    assert 2*(s + k - 1) <= delta0*M / 2
                    placement(M, n, D, k, s, delta)
                    counts['n=2M' if n == 2*M else 'n>2M'] += 1
    print("Combined interval placements:", sum(counts.values()), dict(counts))


def increasing_only_grid():
    """Corollary 1.6 at the rounded peaks and their immediate neighbours."""
    counts = Counter()
    for h in range(42, 201):
        M = 1 << h
        J = dyadic_ceiling(h)
        k, D = J + 1, M // J
        assert J // 2 < h <= J and D*J == M and k*D < 2*M
        for exponent in (Q(1, 3), Q(2, 3)):
            peak = power_floor(M, exponent)
            for s in (peak - 1, peak, peak + 1):
                L, excess = placement(M, 2*M, D, k, s, Q(1, h))
                assert M < L <= M + D and (L - M)*h <= M
                # Upper bounds of orders J and M^(1/3) sqrt(J), respectively.
                scale6 = J**6 if exponent == Q(1, 3) else M*M*J**3
                assert (L*excess)**6 <= (8*D*INTERVAL_FACTOR)**6 * scale6
                assert k**6 * scaled_sixth(D, ceil_div(s, k), True) <= (8*D)**6 * scale6
                counts[str(exponent)] += 1
    print("Increase-only placements:", sum(counts.values()), dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    check_gap()
    single_grid(False)
    single_grid(True)
    interval_grid()
    local_grid()
    increasing_only_grid()
