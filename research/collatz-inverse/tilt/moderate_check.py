"""Small exact checks for the marked estimates and the first-visit criterion. Python 3.10+ standard library.

This checks the marked recurrences, the convolution of their defects,
the weak path inequality and first-visit weights. No asymptotic assertion
is certified by these tests.
"""

from collections import Counter
from fractions import Fraction
from math import comb
from functools import lru_cache


def steps(v, budget, left):
    """Generate compatible odd roots by inverse steps."""
    for g in range(1, budget-left+2):
        y, remainder = divmod((v << g) - 1, 3)
        if remainder == 0:
            yield g, y


def ucost(i, d):
    """Integer pair interpreted as the exact rational exp(7 U_i ln 2)."""
    return Fraction(1 << (7*d), 3**(8*i))


@lru_cache(None)
def words(v, n, budget, pure):
    """Return a tuple of (word, endpoint) pairs."""
    if not n:
        return (((), v),)
    out = []
    stack = [((), 0, v)]
    while stack:
        w, d, z = stack.pop()
        for g, y in steps(z, budget-d, n-len(w)):
            new = w + (g,)
            if pure and ucost(len(new), d+g) <= 1:
                continue
            if len(new) == n:
                out.append((new, y))
            else:
                stack.append((new, d+g, y))
    return tuple(out)


def step(y):
    return (3*y+1)//2 if y & 1 else y//2


def record(w, j0):
    n, d = len(w), sum(w)
    return all(ucost(n, d) < ucost(i, sum(w[:i]))
               for i in range(j0, n))


def marks(w, y):
    return (sum(w), w[0], w[-1], y % 9)


def count_checks(v, n, D, m):
    """Exact pure marked decomposition and weak record path."""
    lhs = Counter(marks(w, y) for w, y in words(v, n, D, m > 0))
    rhs = Counter()
    seen = 0
    for j in range(m, n+1):
        for w, y in words(v, j, D-(n-j), m > 0):
            if not record(w, m):
                continue
            if not m:
                x = y
                for b in range(sum(w)+1):
                    assert (x**8 << b) >= y**8
                    seen += 1
                    if b < sum(w):
                        x = step(x)
                assert x == v
            for g, z in words(y, n-j, D-sum(w), True):
                rhs[marks(w+g, z)] += 1
    assert lhs == rhs
    return len(lhs), seen


def free_sums(l, D):
    if not l:
        yield 0, 1
    else:
        for d in range(l, D+1):
            yield d, comb(d-1, l-1)


def shifted_defect(v, m, r, n, D):
    """Compare marked model defects with trit weights multiplied by 9.

    The whole law has been divided by 3^r, with all occurrences of
    2^(-d) left implicit. A prefix of length j then costs 3^j.
    The uniform final trits are common and can be suppressed.
    """
    out = Counter()
    for w, _ in words(v, r, D-(n-r), True):
        for d, count in free_sums(n-r-1, D-sum(w)-1):
            for g in range(1, D-sum(w)-d+1):
                out[sum(w)+d+g, w[0], g] += count
    for j in range(m, 2*m+1):
        for b, y in words(v, j, D-(n-j), True):
            if not record(b, m):
                continue
            for w, _ in words(y, r, D-sum(b)-(n-j-r), True):
                s = sum(b)+sum(w)
                for d, count in free_sums(n-j-r-1, D-s-1):
                    for g in range(1, D-s-d+1):
                        out[s+d+g, b[0], g] -= 3**j * count
    return out


def defects():
    checked = 0
    m, r, D = 2, 1, 23
    for v in (1, 2, 5, 7, 11, 13, 101):
        basic = shifted_defect(v, m, r, 3*m, D)
        for n in range(3*m+1, 3*m+5):
            lhs = shifted_defect(v, m, r, n, D)
            rhs = Counter()
            for (s, p, g), c in basic.items():
                for b, size in free_sums(n-3*m, D-s):
                    rhs[s+b, p, g] += c*size
            assert lhs == rhs
            checked += sum(c != 0 for c in lhs.values())
    return checked


def first_visits():
    tested = 0
    for y in range(1, 1000, 2):
        if y % 3 == 0:
            continue
        z, product, s = y, Fraction(1), 0
        seen = set()
        for i in range(200):
            if z in seen:
                break
            seen.add(z)
            gain = Fraction(3**i, 1 << s)
            assert gain * product == Fraction(z, y)
            assert product ** 3 <= 3*(i+1)
            tested += 1
            product *= Fraction(3*z+1, 3*z)
            z = 3*z+1
            d = (z & -z).bit_length()-1
            z >>= d
            s += d
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to retain assertions.')
    coefficients, weak, cases = 0, 0, 0
    for v in (1, 2, 5, 7, 8, 11, 13, 14, 27, 49, 71, 101):
        for n in range(2, 7):
            for m in sorted({0, 1, n//2, n}):
                a, b = count_checks(v, n, 21, m)
                cases += 1
                coefficients += a
                weak += b
    print('marked coefficient comparisons:', cases, coefficients)
    print('weak record inequalities:', weak)
    print('nonzero shifted signed defects:', defects())
    print('exact first-visit gains:', first_visits())
