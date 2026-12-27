"""Integer and rational checks for coalescing clocks.

The optional numerical quadrature at the end uses standard floating-point
arithmetic. None of the finite tests certifies a probabilistic limit.
"""
from collections import Counter
from fractions import Fraction
from math import exp, log, pi, sqrt
from random import Random

checks = Counter()


def advance(x, n):
    k = 0
    for _ in range(n):
        if x % 2:
            x, k = (3*x+1)//2, k+1
        else:
            x //= 2
    return x, k


def truncation():
    for n in range(1, 14):
        modulus = 1 << n
        for residue in range(modulus):
            x = residue-modulus
            H = []
            for m in range(1, n+1):
                ell = n-m
                xm = x >> ell
                erased = (residue >> ell) << ell
                k = advance(xm, m)[1]
                assert advance(erased, n)[1] == k
                assert advance(xm, m)[1] == advance(xm+(1<<m), m)[1]
                H.append(k)
                checks["truncation identities"] += 1
                if m >= 2 and H[-1] != H[-2]:
                    assert xm % 2 == 1
                    assert advance(xm, m) != advance(xm-1, m)
                    checks["adjacent discrepancies"] += 1
            for h in set(H):
                count = H.count(h)
                checks["terminal tie pairs"] += count*(count-1)//2


def cell_map():
    for L in range(1, 7):
        cells = set()
        for j in range(2**L):
            x = Fraction(3*j+1, 3*(1 << L))
            for z in range(3**L):
                theta = ((x-z)/(3**L)) % 1
                index = int(theta*(6**L))
                assert index == (j - (z << L)) % (6**L)
                assert index not in cells
                cells.add(index)
                checks["circle cell indices"] += 1
        assert len(cells) == 6**L


def covariance():
    rng = Random(20261227)
    for _ in range(900):
        n = rng.randrange(4, 131)
        ell = [rng.randrange(n//2+1) for _ in range(2)]
        x = rng.getrandbits(n)
        shifts = [rng.randrange(-(1 << (2*n)), 1 << (2*n))
                  for _ in range(2)]
        starts = [((x >> l) + h) << l for l, h in zip(ell, shifts)]
        b = max(ell)
        states = [advance(y, b) for y in starts]
        active = 0
        products = 0
        for t in range(b, n):
            inputs = [s for s, k in states]
            clocks = [k for s, k in states]
            i, j = sorted((0, 1), key=lambda j: clocks[j])
            d = clocks[j]-clocks[i]
            a = inputs[j]-3**d*inputs[i]
            U = [(y << t)-3**k*y0 for (y,k),y0 in zip(states,starts)]
            assert all(u >= 0 and u % (1 << l) == 0 for u,l in zip(U,ell))
            assert ((a << t)-U[j]) % (3**d) == 0
            checks["intercept congruences"] += 1
            lifted = [z+3**k for z,k in states]
            A = 1 if (inputs[0]+inputs[1]) % 2 == 0 else -1
            assert A == (1 if (lifted[0]+lifted[1]) % 2 == 0 else -1)
            inc = inputs[1] % 2 - inputs[0] % 2
            assert inc == -(lifted[1] % 2 - lifted[0] % 2)
            assert 2*inc**2 == 1-A
            active += abs(inc)
            products += A
            assert 2*active == (t+1-b)-products
            checks["predictable changes"] += 1
            states = [(advance(y, 1)[0], k+(y % 2)) for y,k in states]


def arrow_dual():
    starts = (-2, 0, 2)
    for n in range(1, 4):
        labels = [(t,x) for t in range(n)
                  for x in range(-2-t, 3+t, 2)]
        for mask in range(1 << len(labels)):
            arrows = {key: (1 if mask & (1 << i) else -1)
                      for i,key in enumerate(labels)}
            ends = []
            for x in starts:
                for t in range(n):
                    x += arrows[t,x]
                ends.append(x)
            targets = (-1, 1) if n % 2 == 0 else (0,)
            for y in targets:
                z = y
                for t in range(n-1, -1, -1):
                    z -= arrows[t,z]
                for x, end in zip(starts, ends):
                    assert (x < z) == (end < y)
                    checks["discrete dual comparisons"] += 1


def quadrature():
    # The rational form of the integral in the high-resolution asymptotic.
    n = 1 << 14
    def integrand(t):
        return t*t*(1+t)*(2-log(t))/(1+t+t*t)**3 if t != 0 else 0.0
    total = sum((4 if i % 2 else 2)*integrand(i/n) for i in range(1,n))
    area = (total + integrand(1))/(3*n)
    numeric = area*27/(pi*sqrt(3))
    analytic = (pi+3*sqrt(3)*log(3))/(4*pi)
    assert abs(numeric-analytic) < 1e-11
    print("High-resolution constant, quadrature", format(numeric, ".13f"))
    print("High-resolution constant, formula   ", format(analytic, ".13f"))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions must be enabled.")
    for test in (truncation, cell_map, covariance, arrow_dual):
        test()
    for name in sorted(checks):
        print(f"{name:34s} {checks[name]:8d}")
    print("All finite identity checks passed.")
    quadrature()
