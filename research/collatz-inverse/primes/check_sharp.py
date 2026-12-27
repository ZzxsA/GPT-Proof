"""Finite exact checks for the binary threshold section. Uses only the Python standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def parity_polynomial(bits, sign):
    a, b, c = 1, 0, 1
    for bit in bits:
        if bit:
            a, b = 3*a, 3*b+sign*c
        c *= 2
    return a, b, c


def carry_checks():
    cases = 0
    for m in (1, 5, 7, 11, 25):
        for j in range(3, 7):
            q = 3**j*m
            q2 = q//9
            for a in range(1, min(700, q)):
                if a % 3 == 0:
                    continue
                A = (a + q//2) % q - q//2
                star = max(2, (A & -A).bit_length())
                for b in range(2, 11):
                    B = (A*pow(2**b, -1, q2) + q2//2) % q2 - q2//2
                    d, remainder = divmod(2**b*B - A, q2)
                    assert remainder == 0
                    assert abs(d) <= 2**(b+2)
                    if 18*abs(A) <= q:
                        if b < star:
                            assert d == 0
                        if b == star:
                            assert d and 8*abs(B) >= q2
                    cases += 1
    return cases


def mixing_checks():
    """Compare two exact counts at every trit, coefficient and residue.

    All masses are multiplied by 2**t * 3**k. The entire suffix law is
    computed from parity polynomials. Its top trit difference is then
    computed independently from the exact geometric-gap hitting dates.
    """
    cases = 0
    for sign in (1, -1):
        for t in range(1, 11):
            for k in range(1, 5):
                Q = 3**k
                observed = Counter()
                for w in product((0, 1), repeat=t):
                    a, b, c = parity_polynomial(w, sign)
                    g = min(a, Q)
                    y = (b*pow(c, -1, g)) % g
                    for z in range(y, Q, g):
                        observed[sum(w), z] += g
                expected = Counter()
                for s in range(k, t+1):
                    for prefix in combinations(range(1, s), k-1):
                        y = sum(sign * 3**i * pow(2**d, -1, Q)
                                for i, d in enumerate(prefix+(s,))) % Q
                        for j in range(k, t-s+k+1):
                            weight = Q * comb(t-s, j-k)
                            expected[j, y] += weight
                            for v in range(3):
                                expected[j, (y+v*(Q//3)) % Q] -= weight//3
                for j in range(t+1):
                    for z in range(Q):
                        component = sum(observed[j, (z+v*(Q//3)) % Q] for v in range(3))
                        assert 3*observed[j, z] - component == 3*expected[j, z]
                        cases += 1
    return cases


def expansion_checks():
    """Check the first-order binomial identity and a finite error bound."""
    def atoms(t, j):
        return comb(t, j) if 0 <= j <= t else 0

    cases = 0
    for t in range(1, 43):
        for s in range(1, t+1):
            for k in range(1, s+1):
                error = 0
                for j in range(t+1):
                    main = atoms(t, j) * (t+(2*k-s)*(2*j-t))
                    exact = t * 2**s * atoms(t-s, j-k)
                    error += abs(exact-main)
                    if s == 1:
                        assert exact == main
                assert error <= 4*s*s*2**t
                cases += 1
    return cases


def coefficient_checks():
    x = Fraction(1, 4)
    even = 2*x/(1-x)-2*x/(1-x)**2
    odd = Fraction(1, 2)*(1/(1-x)-2*x/(1-x)**2)
    assert even == -Fraction(2, 9) and odd == -even
    return 2


if __name__ == '__main__':
    for test in (carry_checks, mixing_checks, expansion_checks, coefficient_checks):
        print(test.__name__, test())
