#!/usr/bin/env python3
"""Exact finite checks for the Fourier ranks in Sections 2, 3, 5, 6, 7 and Appendix A.

Run with Python 3.10 or newer, without -O. No third-party modules or input files
are needed. Sets of labels at orders up to nine are represented by bit masks.
The rank oracle does not use the minimum-rank formula being checked.
"""
from functools import lru_cache
from math import gcd
from random import Random

ORDERS = {2: 2, 3: 3, 4: 2, 5: 5, 7: 7, 8: 2, 9: 3, 16: 2, 32: 2}


def members(mask):
    """Yield the elements of a bit set."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def subset_masks(mask):
    """Yield every submask, including the empty mask."""
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


@lru_cache(None)
def powers(n):
    """Coordinates of X^e modulo Phi_n, for 0 <= e < n, in ascending powers."""
    if n == 10:
        phi = [1, -1, 1, -1, 1]
    else:
        # Phi_(p^a) = 1 + X^(n/p) + ... + X^((p-1)n/p).
        step = n // ORDERS[n]
        phi = [int(i % step == 0) for i in range(n - step + 1)]
    degree = len(phi) - 1
    row = [1] + [0] * (degree - 1)
    table = []
    for _ in range(n):
        table.append(tuple((i, c) for i, c in enumerate(row) if c))
        high = row[-1]
        row = [0] + row[:-1]
        for i in range(degree):
            row[i] -= high * phi[i]
    assert row == [1] + [0] * (degree - 1)
    return degree, table


def integer_rank(rows):
    """Exact rational rank by integer row operations, removing common content."""
    pivots = {}
    for row in rows:
        while row:
            i = min(row)
            if i not in pivots:
                pivots[i] = row
                break
            pivot = pivots[i]
            g = gcd(pivot[i], row[i])
            a, b = pivot[i] // g, row[i] // g
            if a != 1:
                row = {j: a * v for j, v in row.items()}
            for j, v in pivot.items():
                value = row.get(j, 0) - b * v
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
            if row:
                common = gcd(*row.values())
                if common > 1:
                    row = {j: v // common for j, v in row.items()}
    return len(pivots)


def exact_rank(n, rows, cols):
    """Replace each Fourier entry by its rational multiplication matrix."""
    degree, table = powers(n)

    def expanded_rows():
        for y in rows:
            block = [{} for _ in range(degree)]
            for j, x in enumerate(cols):
                for b in range(degree):
                    for i, value in table[(x * y + b) % n]:
                        block[i][degree * j + b] = value
            yield from block

    # Scalar restriction multiplies the rank by [Q(zeta_n):Q].
    rank, rem = divmod(integer_rank(expanded_rows()), degree)
    assert not rem
    return rank


def rank_table(n):
    """Use affine symmetries for elimination, then restore all multiplicities."""
    masks = range(1 << n)
    units = [a for a in range(n) if gcd(a, n) == 1]
    # Translations scale rows/columns, units act by cyclotomic automorphisms.
    rep = [min(sum(1 << ((a * i + b) % n) for i in members(s))
               for a in units for b in range(n)) for s in masks]
    reduced = {}
    for f in sorted(set(rep)):
        for v in sorted(set(rep)):
            if v <= f:
                rank = exact_rank(n, tuple(members(f)), tuple(members(v)))
                reduced[f, v] = reduced[v, f] = rank
    return [[reduced[f, v] for v in rep] for f in rep]


def reverse(n, p, i):
    result = 0
    while n > 1:
        result = p * result + i % p
        i //= p
        n //= p
    return result


@lru_cache(None)
def hits(n, p, k, v):
    """Recursive quantity in (2.4), independent of the rank computations."""
    if n == 1:
        return k * v
    size = n // p
    t, u = divmod(k, size)
    counts = [0] * size
    for x in members(v):
        counts[x % size] += 1
    remainder = sum(1 << i for i, c in enumerate(counts) if c > t)
    return sum(min(t, c) for c in counts) + hits(size, p, u, remainder)


def classes(n, modulus):
    return [sum(1 << x for x in range(i, n, modulus)) for i in range(modulus)]


def check_profiles(n, rank, divisors):
    """(2.3), (2.4), cardinality minima, generalized weights and zero sets."""
    p = ORDERS[n]
    masks = range(1 << n)
    by_size = [[] for _ in range(n + 1)]
    balanced = [[] for _ in range(n + 1)]
    partitions = [classes(n, d) for d in divisors]
    for s in masks:
        k = s.bit_count()
        by_size[k].append(s)
        for parts in partitions:
            counts = [(x & s).bit_count() for x in parts]
            if max(counts) - min(counts) > 1:
                break
        else:
            balanced[k].append(s)
    perm = [reverse(n, p, i) for i in range(n)]
    prefix = [sum(1 << j for j in perm[:k]) for k in range(n + 1)]
    full = (1 << n) - 1
    profiles = []
    for v in masks:
        best = []
        for k in range(n + 1):
            actual = min(rank[f][v] for f in by_size[k])
            overlap = max((i & v).bit_count() for i in balanced[k])
            assert actual == rank[prefix[k]][v] == overlap == hits(n, p, k, v)
            # The complementary suffix gives the same minimum.
            assert actual == rank[full ^ prefix[n - k]][v]
            best.append(actual)
        profiles.append(best)
        # The subspace supported on S has dimension |V|-r(S^c,V).
        m = v.bit_count()
        weights = []
        for j in range(1, m + 1):
            direct = min(s.bit_count() for s in masks if m - rank[full ^ s][v] >= j)
            zeros = max(k for k in range(n + 1) if hits(n, p, k, v) <= m - j)
            assert direct == n - zeros
            assert m - rank[prefix[zeros]][v] == j
            weights.append(direct)
        if n == 8 and v == 0b00110011:
            assert best == [0, 1, 2, 2, 2, 3, 4, 4, 4] and weights == [3, 4, 7, 8]
    for k in range(n + 1):
        for m in range(n + 1):
            assert min(profiles[v][k] for v in by_size[m]) == \
                rank[prefix[k]][prefix[m]] == sum(i < m for i in perm[:k])
    return profiles


def check_rectangles(n, rank, divisors, profiles):
    """Check (2.5)--(2.9), (3.6) and the dyadic distinct-residue bound (5.6)."""
    p = ORDERS[n]
    masks = range(1 << n)
    full = (1 << n) - 1
    nonempty = range(1, full + 1)
    # counts[d][s] counts elements of s by residue modulo d.
    counts = {d: [[(s & part).bit_count() for part in classes(n, d)]
                  for s in masks] for d in divisors}
    cap = {d: [sum(c > 0 for c in row) for row in counts[d]] for d in divisors}
    # These unnormalized variances use classes of size n/d.
    var = {d: [sum(c * (n // d - c) for c in row) for row in counts[d]]
           for d in divisors}
    bounds = layers = positive = moments = between = 0
    for v in nonempty:
        m = v.bit_count()
        distinct = [j for j in divisors if cap[j][v] == m]
        # A full union has no partly occupied residue class.
        unions = [d for d in divisors if cap[d][v] * (n // d) == m]
        for d in unions:
            residues = sum(1 << i for i, c in enumerate(counts[d][v]) if c)
            for k in range(n + 1):
                u = k % d
                assert n * profiles[v][k] - k * m == n * hits(d, p, u, residues) - u * m
        for f in nonempty:
            k, r = f.bit_count(), rank[f][v]
            excess = n * r - k * m
            nu = k - rank[f][full ^ v]
            assert nu == m - rank[full ^ f][v]
            assert n * nu <= k * m <= n * r
            for d in divisors:
                if d >= k:
                    assert d * r >= k * cap[d][v]
                if m * d <= n:
                    assert excess >= m * (cap[n // d][f] * d - k)
            for d in unions:
                b, u = divmod(k, d)
                for kappa in divisors:
                    if u <= kappa <= d:
                        rhs = u * (cap[kappa][v] * (n // kappa) - m)
                        assert excess >= rhs
                        if n in (4, 8) and b == 1 and u and kappa == 1 << (u - 1).bit_length():
                            layers += 1
                            positive += int(rhs > 0)
            for prev, j in zip(divisors, divisors[1:]):
                # A_V(prev) = var[prev][v] / (n * (n/prev)).
                # L B_F(j) = var[n/j][f] / j.
                assert (k * m - n * nu) * (n // prev) * j >= var[prev][v] * var[n // j][f]
                bounds += 1
                if m * prev <= n:
                    total = 0
                    for i, size in enumerate(counts[n // j][f]):
                        small = counts[n // prev][f][i::n // j]
                        occupied = sum(c > 0 for c in small)
                        term = min(m * j, n * occupied) - m * size
                        assert term >= 0
                        total += term
                    assert excess >= total
                    between += 1
            if n in (4, 8):
                for sigma in divisors:
                    M = max(counts[n // sigma][f])
                    for j in distinct:
                        assert r * (k * sigma + 2 * m * M * sigma + 2 * j * M) >= k * m * sigma
                        moments += 1
    return bounds, layers, positive, moments, between


def check_gains(n, rank, divisors):
    """Conditional rank gain in (5.3), for adding one whole input class."""
    total = 0
    full = (1 << n) - 1
    for k in divisors:
        groups = classes(n, k)
        cosets = classes(n, n // k)
        additions = []
        for i, group in enumerate(groups):
            for other in subset_masks(((1 << k) - 1) ^ (1 << i)):
                v = sum(groups[t] for t in members(other))
                additions.append((v, v | group))
        for c in range(1 << n):
            touched = sum(bool(c & part) for part in cosets)
            for d in subset_masks(full ^ c):
                whole, base = rank[c | d], rank[d]
                for before, after in additions:
                    delta = (whole[after] - base[after]) - (whole[before] - base[before])
                    assert 0 <= delta <= touched
                total += len(additions)
    return total


def check_restricted(n, rank):
    """Check (6.4) after squaring and averaging over odd units, exactly."""
    pairs = [(outer, inner) for outer in range(1, 1 << n)
             for inner in subset_masks(outer) if inner]
    if n == 4:
        tests = range(len(pairs) ** 2)
    else:
        tests = Random(20261227).sample(range(len(pairs) ** 2), 8000)

    @lru_cache(None)
    def energy(y, t):
        # n^2 times the averaged square of one Gram entry, for frequency gap t.
        return sum((1 if z == 0 else -1 if z == n // 2 else 0)
                   for i in members(y) for j in members(y)
                   for z in [((i - j) * t) % n])

    for index in tests:
        row_pair, col_pair = divmod(index, len(pairs))
        d, y = pairs[row_pair]
        p, f = pairs[col_pair]
        # a=n R_0, b=n ||A_0 Theta||_F^2, h=n ||M||_F^2,
        # g=n^2 E_v ||A_v^* M_v||_F^2.
        a = n * rank[d][p] - d.bit_count() * p.bit_count()
        b = d.bit_count() * f.bit_count()
        h = y.bit_count() * f.bit_count()
        g = sum(energy(y, (x - z) % n) for x in members(f) for z in members(p))
        assert a >= 0 and g >= 0
        # n h^2 <= 2 g (a+b+2 sqrt(ab)). Check the sign before squaring.
        residual = n * h * h - 2 * g * (a + b)
        assert residual <= 0 or residual * residual <= 16 * g * g * a * b
    return len(tests)


def finite_minors():
    """The order-10 counterexample and the finite minors in Lemmas 7.2--7.3."""
    assert exact_rank(10, [0, 1, 2, 6], [0, 1, 3, 4]) == 3
    t = [x for x in range(16) if x % 4 < 3 and x // 4 < 3]
    d = [x for x in range(16) if x not in t]
    info16 = (exact_rank(16, d, d), exact_rank(16, t, t), len(d) - exact_rank(16, d, t))
    assert info16 == (7, 9, 1)
    w = [x for x in range(32) if x % 16 in t]
    second = [2 * j + 1 for j in t]
    late = [2 * j + 1 for j in d]
    left = list(range(0, 14, 2)) + second
    info32 = (exact_rank(32, w, left), exact_rank(32, w, second + late),
              exact_rank(32, w, second), len(late) - exact_rank(32, w, late))
    assert info32 == (16, 9, 9, 1)
    print("n=10 rank 3; n=16 (r,r,nu)", info16, "n=32 (r,r,r,nu)", info32)


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions. Do not run Python with -O.")
    total_rect = total_profiles = total_bounds = total_between = 0
    expected = {4: (12, 8, 1215, 2997, 4225), 8: (1548, 1232, 374340, 6961221, 8000)}
    for n in (2, 3, 4, 5, 7, 8, 9):
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        rank = rank_table(n)
        profiles = check_profiles(n, rank, divisors)
        bounds, layers, positive, moments, between = check_rectangles(n, rank, divisors, profiles)
        total_rect += ((1 << n) - 1) ** 2
        total_profiles += len(profiles) * (n + 1)
        total_bounds += bounds
        total_between += between
        print("n =", n, "rectangles", ((1 << n) - 1) ** 2,
              "profiles", len(profiles) * (n + 1), "(3.6)", bounds, "(2.9)", between)
        if n in expected:
            values = (layers, positive, moments, check_gains(n, rank, divisors), check_restricted(n, rank))
            print("  layers, positive, (5.6), gain steps, (6.4):", values)
            assert values == expected[n]
    assert (total_rect, total_profiles, total_bounds) == (343519, 8764, 734915)
    print("Totals: rectangles", total_rect, "profiles", total_profiles,
          "(3.6)", total_bounds, "(2.9)", total_between)
    finite_minors()
    print("All rank checks passed.")


if __name__ == "__main__":
    main()
