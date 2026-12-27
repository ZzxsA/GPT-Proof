"""Finite checks independent of the asymptotic proof in critical-parity.

Enumerates the two distinguished residue classes, legal returns to each
class over short words, and the rearrangement constants for the miss test.
"""

from itertools import product
from math import erf, exp, log, pi, sqrt


def congruences():
    wins = 0
    exceptions = set()
    for m in range(4, 1500):
        allowed = set()
        for a, b, odd in product((1, 2), (1, 2), (0, 1)):
            if (2*b - (3*a+1 if odd else a)) % m == 0:
                allowed.add((a, b, odd))
        if allowed != {(1, 2, 1), (2, 1, 0)}:
            exceptions.add(m)
        else:
            wins += 1
    assert exceptions == {5}
    for n in range(1, 12001):
        bit = n % 2
        bit2 = ((3*n+1 if bit else n)//2) % 2
        assert (bit == bit2) == (n % 4 not in {1, 2})
        assert (bit == bit2 == 1) == (n % 4 == 3)
    return wins


def returns():
    checked = 0
    for j in range(1, 16):
        for z in (1, 2):
            words = []
            for w in product((0, 1), repeat=j):
                v = z
                for t, bit in enumerate(w):
                    v = 3*v + (1 << t) if bit else v
                if v == z << j:
                    words.append(w)
                checked += 1
            expected = [tuple((z + i) % 2 for i in range(j))] if j % 2 == 0 else []
            assert words == expected
    return checked


def weights():
    a, b = log(2), log(3)
    sigma = b / (2*(a-b/2)**1.5)
    assert a/log(16/5) > 7/12
    N = 1 << 16
    for D in (1, 3):
        target = 0.5*((4/3)**(1/D)-1)
        assert target <= 1/(6*D) + 1e-15
        lower = b - (2*a-b)/D
        weight = sum(1.5*b*exp(-v) for j in range(N)
                     if (v:=b*(j+0.5)/N) > lower)/N
        assert abs(weight-target) < 2/N
    for s0 in (-3, -1, -0.01, 0, 0.01, 0.4, 2, 4):
        s = s0*sigma
        phi = exp(-s0*s0/2)/sqrt(2*pi)
        expected = (1-erf(abs(s0)/sqrt(2)))/2 + 2*max(s0, 0)*phi
        step = 16*sigma/N
        actual = sum(min(phi, exp(-((step*(j+0.5)-s)/sigma)**2/2)/sqrt(2*pi))
                     for j in range(N))*step/sigma
        assert abs(expected - actual) < 2e-8
    return N


if __name__ == "__main__":
    print("Congruence pairs verified:", congruences())
    print("Affine numerators verified:", returns())
    print("Rearrangement and Gaussian quadrature size:", weights())
