"""Exact arithmetic checks for the short-deadline and landing paper.
Rational outer bounds certify the displayed constants. Finite combinatorial
checks are diagnostics only. Standard library, Python 3.10 or later.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial

B = 10**24


def out(lo, hi):
    assert lo <= hi
    return F((B*lo)//1, B), F(-((-B*hi)//1), B)


def ln(x):
    # atanh series with geometric tail, rounded out
    x = F(x)
    if x < 1:
        l, u = ln(1/x)
        return -u, -l
    t = (x-1)/(x+1)
    assert 0 <= t <= F(3, 4)
    s = F(0)
    p = t
    for j in range(120):
        s += (2*p/(2*j+1)*B)//1
        p *= t*t
    return out(s/B, (s+120)/B + 2*p/((1-t*t)*241))


def entropy(p):
    a, b = ln(p)
    c, d = ln(1-p)
    return out(-p*b-(1-p)*d, -p*a-(1-p)*c)


def exp_small(x):
    assert 0 <= x <= F(1, 10)
    s = sum(x**i/factorial(i) for i in range(20))
    return out(s, s+2*x**20/factorial(20))


def certify():
    a, b = ln(2)
    c, d = ln(3)
    p, q = out(a/d, b/c)
    assert F(1, 2) < p < q < 1
    # Entropy decreases on this range.
    gamma0 = 1-entropy(p)[1]/a
    assert gamma0 > F('0.05004447')
    assert 1-entropy(q)[0]/b < F('0.05004448')
    assert F('6.95211899') < 1/(b-c/2) < 1/(a-d/2) < F('6.95211900')
    print('Rigorous lower bounds for C*A(gamma)*(1-gamma/gamma0)-gamma:')
    for C, g in [(7, '0.00032'), (8, '0.0062'), (12, '0.0204'),
                 (20, '0.032'), (40, '0.0409')]:
        s = F(g)
        amin = s*a-ln((1+exp_small(s*d)[1])/2)[1]
        margin = C*amin*(1-s/gamma0)-s
        units = int(margin*10**12)
        assert units > 0
        print('C =', C, 'gamma =', g, 'margin >=', units, '* 10^-12')
    p1 = out(F(0), (F(1, 3)+F('0.0667'))*3*b/(4*c))[1]
    assert 0 < p1 < F(1, 2)
    assert F(4, 3)*entropy(p1)[1]/a < F('0.93334')
    print('Four-piece entropy comparison: passed.')


def excursions():
    count = groups = 0
    for d in range(1, 14):
        slices = defaultdict(dict)
        for code in range(1 << (d-1)):
            # All compositions of d.
            ends = [i for i in range(1, d) if (code >> (i-1)) & 1]+[d]
            n = len(ends)
            if any(2**i*3**n < 2**d*3**j for j, i in enumerate(ends, 1)):
                continue
            numerator = sum(3**j * 2**(d-i) for j, i in enumerate(ends))
            assert 3*numerator <= n*3**n
            root = numerator*pow(2, -d, 3**n) % 3**n
            bucket = slices[n, root]
            assert numerator not in bucket and root % 3
            bucket[numerator] = code
            count += 1
        for (n, root), words in slices.items():
            assert len(words) <= 1+F(n, 3)
            groups += 1
    print('Excursion words:', count, 'residue groups:', groups)


def step(x):
    return (x//2 if x % 2 == 0 else (3*x+1)//2)


def cuts():
    K, X = 12, 2**26
    offsets = good = late = arrivals = 0
    patterns = set()
    for x in range(X, X+2**K):
        v = (x & -x).bit_length()-1
        z, code = x, 0
        for i in range(K):
            code += (z % 2) << i
            z = step(z)
        assert code not in patterns
        patterns.add(code)
        if v > K//2:
            continue
        U, initial = K-v, x >> v
        z = initial
        q, y, states, ns = [F(1)], [F(0)], [z], [0]
        odd = []
        for j in range(1, U+1):
            bit = z % 2
            z = step(z)
            states.append(z)
            ns.append(ns[-1]+bit)
            q.append(F(2**j, 3**ns[-1]))
            y.append(z-initial/q[j])
            if bit:
                odd.append(j)
            assert y[j] == sum((q[i] for i in odd), F())/(2*q[j])
            if q[j] == max(q):
                assert y[j] <= U
            offsets += 1
        for R in (4, 16, 128, 1024, 16384, 65536, X//100, X//8, X//2):
            Bcap = F(X, R*2**v*K**3)
            def eligible(i):
                return q[i]**30 >= 2**U and q[i] <= Bcap and 12*ns[i] >= U
            ok = [i for i in range(1, U+1) if eligible(i) and y[i] <= U]
            if ok:
                j = max(ok)
                assert min(states[:j+1]) > R
                assert max(q[:j+1]) <= 4*U*q[j]
                assert q[j]*(states[j]-U) <= initial <= q[j]*states[j]
                for i in range(j+1, U+1):
                    if eligible(i):
                        assert initial < q[i]*(states[i]-U)
                # Reversed binary suffixes include each inverse gap prefix.
                for i in range(j):
                    assert q[j]/q[i] >= F(1, 4*U)
                good += 1
                if min(states) > R:
                    assert q[U] <= q[j]*8*K**3
                    late += 1
            if min(states) <= R:
                d, n, z = 0, 0, x
                while z > R:
                    d, n, z = d+1, n+z%2, step(z)
                assert d <= K and R < 2*z <= 2*R
                assert x <= F(2**d * z, 3**n) <= x*(1+F(1, 3*R))**d
                arrivals += 1
    assert len(patterns) == 2**K and min(good, late, arrivals) > 0
    print('Parity patterns:', len(patterns), 'offsets:', offsets)
    print('Last cuts:', good, 'surviving cuts:', late, 'landings:', arrivals)


def likelihood():
    p = F(63, 100)
    for k in range(40):
        assert sum(comb(k, j)*(2*p)**j*(2-2*p)**(k-j)
                   for j in range(k+1)) == 2**k
    print('Fair likelihood identities: 40.')


if __name__ == '__main__':
    certify()
    excursions()
    cuts()
    likelihood()
