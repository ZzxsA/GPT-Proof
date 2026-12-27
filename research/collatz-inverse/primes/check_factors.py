"""Finite identities for the small-prime data and exact Collatz marks.

Uses only the standard library. This does not verify asymptotic error terms.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, prod


def prime_factors(n):
    factors = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] += 1
            n //= p
        p += 1
    if n > 1:
        factors[n] += 1
    return factors


def mark(n, sign, t, floor):
    u = j = 0
    while n > floor and u < t:
        odd = n % 2
        j += odd
        n = (n * (1 + 2 * odd) + sign * odd) // 2
        u += 1
    return u, j, n


def check_chains():
    size = 1024
    checked = 0
    for sign in (-1, 1):
        for floor in (0, 1, 2, 3, 15, size):
            for t in (0, 1, 3, 8, 17, 128):
                labels = set()
                for n in range(1, size + 1):
                    z = (n // (n & -n), mark(n, sign, t, floor))
                    assert z not in labels
                    labels.add(z)
                    checked += 1
    return checked


def check_labels():
    # A prime cutoff P=60 and the cofactor cutoff X/P guarantee
    # that each removed prime exceeds Y for n>X/5 and Y<=11.
    size = 6000
    checked = 0
    factors = [Counter()] + [prime_factors(a) for a in range(1, size + 1)]
    for y in (2, 3, 5, 7, 11):
        def label(n):
            d = prod(p**e for p, e in factors[n].items() if p <= y)
            b = sum(1 for p in factors[n] if p > y)
            return d, b

        for n in range(size // 5 + 1, size + 1):
            if any(e > 1 for p, e in factors[n].items() if p > y):
                continue
            d, b = label(n)
            assert (len(factors[n]), sum(factors[n].values())) == (
                len(factors[d]) + b, sum(factors[d].values()) + b)
            for p in factors[n]:
                a = n // p
                if a <= size // 60:
                    assert p > y
                    assert label(a) == (d, b - 1)
                    checked += 1
    return checked


def check_sieve():
    checked = 0
    for y in (2, 3, 4, 5, 7, 11, 15, 23):
        indices = [r for r in range(1, y + 1)
                   if all(a == 1 for a in prime_factors(r).values())]
        mu = {r: (-1)**len(prime_factors(r)) for r in indices}
        g = {r: Fraction(1, prod(p - 1 for p in prime_factors(r)))
             for r in indices}
        G = sum(g.values())
        assert G >= sum(Fraction(1, j) for j in range(1, y + 1))
        lam = {r: r * sum(mu[l // r] * mu[l] * g[l] / G
                          for l in indices if l % r == 0) for r in indices}
        assert lam[1] == 1
        assert all(abs(v) <= r for r, v in lam.items())
        assert sum(lam[r] * lam[s] * Fraction(gcd(r, s), r*s)
                   for r in indices for s in indices) == 1 / G
        for n in range(1, 201):
            bound = sum(lam[r] for r in indices if n % r == 0) ** 2
            assert bound >= int(all(p > y for p in prime_factors(n)))
            checked += 1
    return checked


if __name__ == "__main__":
    print("Doubling chain mark checks:", check_chains())
    print("Labels after removing a large prime:", check_labels())
    print("Selberg majorant checks:", check_sieve())
