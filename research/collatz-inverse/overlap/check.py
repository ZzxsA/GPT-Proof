"""Exact finite checks for A summability transition for translated Collatz measures.

Run with Python 3.9+ and assertions enabled. No external modules or data.
The asymptotic statements are not certified by this script.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb

LIMIT = 14


def direct(n):
    """For each actual x in [0,2^n), compute its trajectory and its endpoint.
    Translate the second start by a multiple of 2^n to match the endpoints.
    """
    mod = 1 << n
    buckets = defaultdict(lambda: ([], []))
    for x in range(mod):
        y, j = x, 0
        for _ in range(n):
            last = y % 2
            j += last
            y = (3*y+1)//2 if last else y//2
        buckets[j, y % (3**j)][last].append((x, y))
    shifts = Counter()
    for (j, _), (left, right) in buckets.items():
        for x, y in left:
            for xx, yy in right:
                h = xx - x + mod*((y-yy)//(3**j))
                assert h and abs(h) <= mod
                shifts[j, h] += 1
                shifts[j, -h] += 1
    return shifts


def reverse():
    """Enumerate the positive compositions by their strictly increasing totals.
    A record contains the last total and the integer 2^LIMIT B of the word.
    """
    counts = Counter()
    shifts = [Counter() for _ in range(LIMIT+1)]
    for j in range(1, LIMIT+1):
        buckets = defaultdict(lambda: ([], []))
        for steps in combinations(range(1, LIMIT+1), j):
            num = sum((3**i) << (LIMIT-s) for i, s in enumerate(steps))
            buckets[num % (3**j)][steps[0] == 1].append((steps[-1], num))
        for left, right in buckets.values():
            for s, num in left:
                for t, den in right:
                    counts[j, s, t] += 1
                    counts[j, t, s] += 1
                    for n in range(max(s, t), LIMIT+1):
                        h, rem = divmod(num-den, (3**j) << (LIMIT-n))
                        assert h and rem == 0
                        shifts[n][j, h] += 1
                        shifts[n][j, -h] += 1
    return counts, shifts


def sources(cnt):
    """Return the signed array 2^(s+t) L_r(s,t) on the exact required box."""
    out = Counter()
    for r in range(1, LIMIT+1):
        for s in range(r, LIMIT+1):
            for t in range(r, LIMIT+1):
                val = 3**r*cnt[r, s, t]
                val -= 3**(r-1)*sum(cnt[r-1, u, v]
                                      for u in range(r-1, s)
                                      for v in range(r-1, t))
                if val:
                    out[r, s, t] = val
    return out


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def mergers():
    counts, shifts = reverse()
    src = sources(counts)
    assert min(src.values()) < 0 < max(src.values())
    total = []
    pairs = 0
    for n in range(1, LIMIT+1):
        assert shifts[n] == direct(n)
        by_j = Counter()
        for (j, h), count in shifts[n].items():
            by_j[j] += count * 3**j
            pairs += count
        for j in range(1, n+1):
            assert by_j[j] == sum(v*choose(n-s, j-r)*choose(n-t, j-r)
                                  for (r, s, t), v in src.items())
        mass = sum(by_j.values())
        assert mass == sum(v*choose(2*n-s-t, n-s)
                           for (r, s, t), v in src.items() if max(s, t) <= n)
        total.append(mass)
    assert total[:3] == [0, 0, 6]
    print("Forward trajectories and reverse pairs agree at all depths 1 to", LIMIT)
    print("Ordered first mergers checked by count and signed shift:", pairs)
    print("Both kernels give 4^N A_N =", *total)


def generating():
    # At alpha=4/5, A=4/5, b=4/3 and the smaller root is 2/3.
    # Check the generating function against exact truncations and a tail bound.
    A, b, root, sq = F(4, 5), F(4, 3), F(2, 3), F(4, 15)
    assert (1-A*(1+b)/4)**2 - A*A*b/4 == sq*sq
    assert (1+root)*(1+b/root)*A/4 == 1
    cutoff, bound, radius = 220, F(14, 15), F(7, 6)
    assert A*(1+radius)*(1+b/radius)/4 <= bound < 1
    for d in range(9):
        partial = sum((A/4)**u * sum(comb(u, l)*comb(u+d, l)*b**l
                                      for l in range(u+1)) for u in range(cutoff))
        # Positivity bounds each constant term by evaluation at radius.
        diff = (1+root)**d/sq - partial
        assert 0 < diff <= (1+radius)**d * bound**cutoff / (1-bound)
    print("Bias generating function checked at alpha=4/5, distances 0 to 8.")


if __name__ == "__main__":
    assert __debug__
    mergers()
    generating()

