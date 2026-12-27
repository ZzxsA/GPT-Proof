#!/usr/bin/env python3
"""Finite checks for Exponential moduli for Collatz parity numerators.
Author ChatGPT (OpenAI). Thanks to ZzxsA for proposing this project.
Only exact integer and rational arithmetic is used. These tests do not
verify the asymptotic arguments or the probabilistic inequalities.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random

rng = Random(341116)
D = 1 << 16


def center(n, m):
    return (n + m//2) % m - m//2


def numer(w):
    out = 0
    for i, a in enumerate(w):
        if a == 1:
            out = 3*out + (1 << i)
    return out


def switches():
    checked = 0
    for d in range(4, 15):
        q = d//4
        m = (5, 7, 11, 13, 25)[d % 5]
        for w in product(range(2), repeat=d):
            for i in range(q):
                pos = 4*i
                if w[pos:pos+4] != (1, 0, 0, 0):
                    continue
                shifted = w[:pos] + (0, 1) + w[pos+2:]
                diff = numer(shifted) - numer(w)
                assert diff == 2**pos * 3**(sum(w)-sum(w[:pos])-1)
                phase = 3**(sum(w)-1)
                for k in range(i):
                    phase *= 16*pow(3, -sum(w[4*k:4*k+4]), m)
                assert (phase-diff) % m == 0
                phase = 2**(4*(q-1)) * 3**sum(w[4*q:])
                for k in range(q-1, i, -1):
                    phase *= 3**sum(w[4*k:4*k+4])*pow(16, -1, m)
                assert (phase-diff) % m == 0
                checked += 1
    print("Four-bit switch identities, both directions:", checked)


def carries():
    checked = 0
    for m in range(5, 140):
        if gcd(m, 6) != 1:
            continue
        for P, Q in ((2, 3), (3, 2)):
            for k in product(range(5), repeat=3):
                ab = [(4, j) if P == 2 else (j, 4) for j in k]
                if Q**sum(b for _, b in ab) < m:
                    continue
                seen = set()
                for r0 in range(1, m):
                    r = center(r0, m)
                    cs = []
                    for a, b in ab:
                        r2 = center(P**a*r*pow(Q, -b, m), m)
                        h, rem = divmod(Q**b*r2-P**a*r, m)
                        assert not rem and abs(h) <= 49
                        cs.append(h)
                        r = r2
                    assert tuple(cs) not in seen
                    seen.add(tuple(cs))
                    checked += 1
    print("Injective carry profiles:", checked)


def exits():
    counts = [0, 0, 0]
    for _ in range(3200):
        P, Q = rng.choice(((2, 3), (3, 2)))
        s = rng.randrange(140)
        u = rng.choice((-1, 1, P, P*P))
        r0 = Q**s*u
        m = (6 << rng.randrange(15, 115))*abs(r0)+1
        A = B = 0
        crossed = side = False
        for _ in range(90):
            k = rng.randrange(5)
            a, b = (4, k) if P == 2 else (k, 4)
            A += a
            B += b
            r = center(r0*P**A*pow(Q, -B, m), m)
            if B <= s:
                v = P**A * Q**(s-B) * u
                assert (r-v) % m == 0
                if D*abs(v) <= m:
                    assert r == v
                elif D*abs(v) < m*(1 << 14):
                    assert D*abs(r) > m
                if not side and D*abs(r) > m:
                    side = True
                    counts[0] += 1
            else:
                if not crossed:
                    crossed = True
                    Ac = A
                    assert 1 <= B-s <= 4
                    if not side:
                        assert D*abs(r) > m
                        assert D*P**A*abs(u) <= P**4*m
                        counts[1] += 1
                q = Q**(B-s)
                value, rem = divmod(q*r-P**A*u,m)
                assert rem == 0
                seed = (-u*P**Ac*pow(m, -1, q)) % q
                assert (value - seed*P**(A-Ac)) % q == 0
                if D*P**A*abs(u) <= m and D*abs(r) <= m:
                    assert abs(value)*D <= 2*q
                counts[2] += 1
                if B-s >= 36:
                    break
    print("Side exits, count exits and seed congruences:", *counts)


def resonance():
    # Rigorous constants for the conditional block mean estimate
    # sqrt(2) < 3/2, 1/sqrt(2) < 71/100, sqrt(3) < 7/4,
    # and 2*pi < 8. Take l=24, r>=24*26.
    assert F(3,2)**2 > 2 and F(71,100)**2 > F(1,2) and F(7,4)**2 > 3
    q = F(51,100)
    l = 24
    r0 = 26*l
    assert F(r0,2*r0-l) <= q
    t = (1+q*F(3,4))*F(71,100)
    assert t < 1
    error = 8*F(3,2)*F(71,100)/(1-t)/(1 << (l//2))
    assert error < F(1,2)
    checked = 0
    for r in range(2, 45):
        m = 4**r-3**r
        assert gcd(m, 6) == 1
        for K in range(1, 9):
            words = [rng.sample([1]*r+[0]*r, 2*r) for _ in range(K)]
            j = pow(3, -r*(K-1), m)
            assert (numer(sum(words, []))*j-sum(map(numer, words))) % m == 0
            checked += 1
    print("Resonant block identities:", checked)
    print("Conditional mean deviation upper bound for r >=", r0, ":", error)


def joint():
    phases = classes = 0
    rng = Random(359140)
    for _ in range(3200):
        d = rng.randrange(12, 96)
        i = rng.randrange(d//8)
        w = [rng.randrange(2) for _ in range(d)]
        w[4*i:4*i+4] = [1, 0, 0, 0]
        w2 = w[:]
        w2[4*i:4*i+4] = [0, 1, 0, 0]
        M = rng.choice((1, 3, 5, 9, 15, 21, 25, 81))
        m = rng.choice((1, 5, 7, 11, 13, 25, 55))
        z = rng.randrange(4*M)
        scale, mod = 1 << d, m << d
        j = rng.randrange(-10, 11)
        r = rng.randrange(m)
        data = []
        for bits in (w, w2):
            C = numer(bits)*pow(3, -sum(bits), mod) % mod
            h = (-(C+z)*pow(M, -1, scale)) % scale
            x = z+M*h
            if x == 0:
                x += M*scale
            t = x
            for b in bits:
                assert (t & 1) == b
                t = (3*t+1)//2 if b else t//2
            assert (t*scale*pow(3,-sum(bits),m)-x-C) % m == 0
            classes += 1
            data.append(m*j*h + scale*r*C)
        R = (scale*r-m*j*pow(M, -1, scale))*pow(3,-1,mod)
        for a in range(i):
            R = (R*16*pow(3,-sum(w[4*a:4*a+4]),mod)) % mod
        assert (data[1]-data[0]-R) % mod == 0
        phases += 1
    print("Joint dyadic and odd switch identities:", phases)
    print("Simultaneous input and terminal reductions:", classes)


if __name__ == "__main__":
    switches()
    carries()
    exits()
    resonance()
    joint()


def backwards():
    rng = Random(421155)
    lifts = rec = 0
    for _ in range(900):
        d = rng.randrange(16, 120)
        m = rng.choice([1, 5, 7, 25, 35, 125])
        M = rng.choice([1, 3, 5, 7, 9, 35, 49])
        j = rng.randrange(-19, 20)
        r = rng.randrange(m)
        if j == r == 0:
            continue
        mod = m << d
        C = (r << d) - m*j*pow(M, -1, 1 << d)
        slot = 3**d
        q0 = 6*slot*(1 << d)+1
        a0 = C*q0//mod
        a = a0 + (C*q0*pow(mod, -1, slot) - a0) % slot
        u = d//8
        count = rng.randint(0, 4*u)
        for t in range(u-1, -1, -1):
            R = ((1 << (4*t))*pow(3, -count, mod)*C) % mod
            A = ((1 << (4*t))*pow(3, -count, q0)*a) % q0
            scale = F(1 << (4*t))*F(3)**(-count)
            assert (F(A,q0)-F(R,mod)-scale*(F(a,q0)-F(C,mod))) % 1 == 0
            lifts += 1
            k = rng.randint(0, 4)
            count -= k
            if t:
                S = ((1 << (4*t-4))*pow(3, -count, mod)*C) % mod
                assert (16*S-3**k*R) % mod == 0
                rec += 1
    print("Reverse rational lift identities:", lifts)
    print("Reverse dyadic recurrences:", rec)


def tree_checks():
    from itertools import product
    count = 0
    for alpha in [0, 1]:
        for D in range(1, 11):
            for n in range(1+D//(1+alpha)):
                d = D-alpha*n
                for bits in product([0,1], repeat=d):
                    if sum(bits) != n:
                        continue
                    nr = numer(bits)
                    mod = 3**n
                    trit = nr*pow(2,-d,mod) % mod
                    S = [j for j,b in enumerate(reversed(bits), 1) if b]
                    rev = sum(3**j*pow(2,-s,mod) for j,s in enumerate(S))
                    assert (trit-rev) % mod == 0
                    for M in (1,3,7):
                        b = (2+n+D)%M
                        word = list(bits)+[1]*alpha
                        N = 1 << (d+alpha)
                        h = (-numer(word)*pow(3,-sum(word),N)-b)*pow(M,-1,N) % N
                        if b+M*h == 0:
                            h += N
                        x = b+M*h
                        z = x
                        for _ in range(D):
                            z = ((3*z+1) >> (1-alpha)) if z&1 else z//2
                        assert z*(1 << d) == 3**n*x+nr
                        assert z%mod == trit and (not alpha or z%2)
                        count += 1
    print("Compressed inverse word, input class and trit identities:", count)


if __name__ == "__main__":
    backwards()
    tree_checks()


def both_classes():
    rng = Random(412547)
    tests = 0
    for _ in range(5200):
        x0 = rng.randrange(1, 1 << 43)
        alpha = rng.randrange(2)
        D = rng.randrange(18, 72)
        v = rng.randrange(9)
        M0 = rng.choice([1, 3, 5, 9, 35])
        h = rng.randrange(alpha, 12)
        m = rng.choice([1, 5, 11, 25, 35])
        M = M0 << v
        z = x0
        bits = []
        unpaired = False
        t = 0
        while t < D:
            if alpha and z&1 and t+1 == D:
                prev = z
                z = 3*z+1
                unpaired = True
                t += 1
                break
            bits.append(z&1)
            z = (3*z+1)//2 if z&1 else z//2
            t += 1 + alpha*bits[-1]
            if len(bits) == v:
                prefix_endpoint = z
        if not v:
            prefix_endpoint = x0
        initial = bits[:v]
        r = sum(initial)
        assert (3**r*x0+numer(initial)) >> v == prefix_endpoint
        next_endpoint = (3**r*(x0+M)+numer(initial)) >> v
        assert next_endpoint-prefix_endpoint == 3**r*M0
        if unpaired:
            assert not (z&1) and z%3 == 1 and prev%2 == 1
            z = prev
        d = len(bits)
        n = sum(bits)
        assert z*(1 << d) == x0*3**n+numer(bits)
        suffix = []
        t = z
        for _ in range(h):
            suffix.append(t&1)
            t = (3*t+1)//2 if t&1 else t//2
        suffix_value = numer(suffix)*pow(3,-sum(suffix),m) % m
        lhs = numer(bits+suffix)*pow(3,-sum(bits+suffix),m) % m
        rhs = ((z+suffix_value)*(1 << d)*pow(3,-n,m)-x0)%m
        assert lhs == rhs
        tests += 1
    print("Even initial modulus, terminal dyadic word and last-step checks:", tests)


if __name__ == "__main__":
    both_classes()
