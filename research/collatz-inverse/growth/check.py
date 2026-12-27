"""Finite checks for Uniform exponential growth of Collatz inverse trees.

All arithmetic in this file is exact. Run with Python 3.10+ and assertions.
The limit theorems are proved in the manuscript.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def log_bounds(x, terms=22):
    """Enclose log of a positive rational with exact atanh remainders."""
    x = Q(x)
    assert x > 0
    if x < 1:
        l, u = log_bounds(1/x, terms)
        return -u, -l
    scale = 0
    while x > 2:
        x /= 2
        scale += 1
    t = (x-1)/(x+1)
    a = sum(2*t**(2*k+1)/(2*k+1) for k in range(terms))
    b = a + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    if scale:
        c, d = log_bounds(2, terms)
        a += scale*c
        b += scale*d
    return a, b


def margin_checks():
    l2, u2 = log_bounds(2)
    l3, u3 = log_bounds(3)
    for theta, target in [(Q(1, 50), Q(1, 100)), (Q(11, 20), Q(1, 1000))]:
        q = 1-theta
        h_lower = -log_bounds(theta)[1] - q/theta*log_bounds(q)[1]
        c_upper = u2/(theta*l3)
        assert theta < l2/u3
        margin_lower = h_lower/u3 - 1 - log_bounds(c_upper, 10)[1]
        assert margin_lower > target
        print("density margin", theta, ">", target)


def direct_tree(z, D, beta):
    """Inverse iteration of the two ordinary maps. Keys include odd count."""
    leaves = {(z, 0)}
    for _ in range(D):
        new = set()
        for x, k in leaves:
            new.add((2*x, k))
            u = (2-beta)*x-1
            if u % 6 == 3:
                new.add((u//3, k+1))
        leaves = new
    assert len(leaves) == len({x for x, _ in leaves})
    return leaves


def via_gaps(z, D, beta):
    """Generate gap words from the denominator-cleared affine numerator."""
    leaves = set()

    def visit(n, s, P, budget):
        m = 3**n
        x, r = divmod((z << s)-P, m)
        assert r == 0
        item = (x << budget, n)
        assert item not in leaves
        leaves.add(item)
        for g in range(1-beta*int(n == 0 and z % 2 == 0), budget-beta+1):
            R = (P << g) + m
            if ((z << (s+g))-R) % (3*m) == 0:
                visit(n+1, s+g, R, budget-g-beta)
    visit(0, 0, 0, D)
    return leaves


def clock_checks():
    cases = leaves = 0
    for z, D, beta in product(range(1, 64), range(16), range(2)):
        a = direct_tree(z, D, beta)
        b = via_gaps(z, D, beta)
        assert a == b
        if z == 1 and D >= 2+beta:
            def step(x):
                return x//2 if x%2 == 0 else (3*x+1)//(2-beta)
            first = 0
            for x, _ in a:
                for j in range(D):
                    if x == 1:
                        break
                    x = step(x)
                else:
                    assert x == 1
                    first += 1
            assert len(a) - first == len(direct_tree(1, D-2-beta, beta))
        cases += 1
        leaves += len(a)
    print("physical clock comparisons", cases, "leaves", leaves)


def pruned():
    # At depth d use all roots modulo 3^(d+1) with all three one-trit extensions.
    vec = [0, 1, 1]
    for d in range(1, 11):
        m = len(vec)
        vals = [0]*(3*m)
        for z in range(1, 3*m):
            if z % 3:
                vals[z] = vec[2*z % m]
                if z % 9 in (2, 8):
                    vals[z] += vec[((2*z-1)//3) % m]
        assert sum(vals) == 2*4**d
        extrema = (min(v for v in vals if v), max(vals))
        if d == 5:
            assert extrema == (2, 8)
        if d <= 7:
            for z in range(1, 3*m):
                assert vals[z] == sum(bool(x % 3) for x, _ in via_gaps(z, d, 0))
        vec = vals
        print("pruned depth", d, "extrema", *extrema, "mean", Q(sum(vals), 2*3**d))


def adjustment():
    cases = 0
    for z, D in product(range(27), range(13, 56)):
        if z % 3 == 0:
            continue
        pairs = []
        for g in range(1, 7):
            y, r = divmod((z << g)-1, 3)
            if r or y % 3 == 0 or ((y << (D-g))-1) % 3:
                continue
            y1 = ((y << (D-g))-1)//3
            y2 = ((z << D)-(1 << (D-g-6))-3)//9
            assert y2-y1 == 7*(1 << (D-g-6))
            assert y1 % 3 or y2 % 3
            pairs.append(g)
        assert len(pairs) == 1
        cases += 1
    print("two-gap completions", cases)
    hits = 0
    for h in range(1, 5):
        m = 3**(h+2)
        t = 2*3**(h+1)
        table = {pow(2, j, m): j for j in range(1, t+1)}
        assert len(table) == t
        for z, D in product(range(m), (t+1, 2*t+9)):
            if z % 3 == 0:
                continue
            for v in range(3**h):
                g2 = table[((z << D)-3-9*v) % m]
                y, r = divmod((z << (D-g2))-1, 3)
                x, s = divmod((y << g2)-1, 3)
                assert r == s == 0 and y % 3 and x % 3**h == v
                hits += 1
    print("marked completions", hits)


def affine_checks():
    cases = groups = 0
    for n in range(1, 7):
        m = 3**n
        row = Counter()
        seen = set()
        for word in product(range(1, 6), repeat=n):
            s = P = 0
            for j, g in enumerate(word):
                P = (P << g)+3**j
                s += g
            b = (P*pow(2, -s, m)) % m
            C, r = divmod((b << s)-P, m)
            assert r == 0 and (s, b, C) not in seen
            seen.add((s, b, C))
            rec = []
            remain = s
            for i in range(n-1, 0, -1):
                P -= 3**i
                g = (P & -P).bit_length()-1
                P >>= g
                remain -= g
                rec.append(g)
            assert P == 1 and tuple([remain]+rec[::-1]) == word
            y = b
            for g in word:
                y, r = divmod((y << g)-1, 3)
                assert r == 0
            assert y == C
            if all((1 << sum(word[i:])) <= 3**(n-i) for i in range(1, n)):
                row[s, b] += 1
            cases += 1
        assert all(3*c <= n+3 for c in row.values())
        groups += len(row)
    print("affine words", cases, "minimum-block groups", groups)


if __name__ == "__main__":
    margin_checks()
    clock_checks()
    pruned()
    adjustment()
    affine_checks()
    print("All exact checks passed.")

