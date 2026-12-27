#!/usr/bin/env python3
"""Finite identity checks for Equidistribution in arithmetic progressions.
ChatGPT (OpenAI). Thanks to ZzxsA for proposing and supporting this project.

The count, congruence and arithmetic checks use integers. The independent
complex character comparisons are numerical consistency checks only.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import tau
from cmath import exp
from random import Random


def T(x):
    return (3*x + 1)//2 if x & 1 else x//2


def orbit(x, d):
    out = [x]
    for _ in range(d):
        out.append(T(out[-1]))
    return out


@lru_cache(None)
def words(n, s):
    out = []
    if s < n:
        return out
    for cuts in combinations(range(1, s), n-1):
        t = (0,) + cuts + (s,)
        w = tuple(v-u for u, v in zip(t, t[1:]))
        P = sum((3**i) << (s-t[i+1]) for i in range(n))
        out.append((w, P))
    return out


def numerator(w):
    S = 0
    P = 0
    for i, a in enumerate(w):
        P = (P << a) + 3**i
        S += a
    return S, P


def char(j, m):
    return exp(1j*tau*(j % m)/m)


def pair_check():
    checked = 0
    for q in range(1, 4):
        for hs in product(range(2, 6), repeat=q):
            strings = [[(h-g, g) for g in range(1, h)] for h in hs]
            for m in (1, 3, 5, 9, 15):
                for j in (1, 2, 17, 53):
                    W = 1
                    S = 0
                    for i, h in enumerate(reversed(hs), 1):
                        W *= sum(char((3+2**g)*(j<<S), (9**i)*m)
                                 for g in range(1, h))
                        S += h
                    reference = 0
                    for pairs in product(*strings):
                        w = sum(pairs, ())
                        s, p = numerator(w)
                        assert s == S
                        reference += char(p*j, (9**q)*m)
                    assert abs(reference-W) <= 1e-10
                    checked += 1
    print("Fourier product comparisons at tolerance 1e-10:", checked)


def grid_check():
    checked = 0
    for b in range(3, 12):
        for h in range(2, b):
            outputs = defaultdict(set)
            for a in range(1, 2**b, 2):
                y = (pow(9, -1, 2**b)*a) % 2**b
                out = y % 2**(b-h)
                outputs[out].add(y)
            assert len(outputs) == 2**(b-h-1)
            for c, preimages in outputs.items():
                assert preimages == {c+(j << (b-h)) for j in range(2**h)}
                labels = {(1 << j) % 2**h for j in range(h-1)}
                assert len(labels) == h-1
                checked += 1
    print("Exact dyadic conditional grids:", checked)


def counts():
    rng = Random(19003562)
    checked = principal = 0
    for trial in range(1600):
        ns = (rng.randrange(1, 4), rng.randrange(1, 4), 2)
        ss = tuple(n + rng.randrange(1, 6) for n in ns)
        d = sum(ss)
        groups = [words(n,s) for n, s in zip(ns, ss)]
        z = rng.randrange(1, 300)
        z += int(z % 3 == 0)
        if trial & 1:
            w = sum((rng.choice(group)[0] for group in groups), ())
            _, P = numerator(w)
            modulus = 3**sum(ns)
            z = (P * pow(1 << d, -1, modulus)) % modulus
            z += modulus * rng.randrange(2**35)
        m = rng.choice((3, 5, 9, 11, 15, 27))
        n1, n2, n3 = ns
        s1, s2, s3 = ss
        all_x = set()
        for triple in product(*groups):
            w = sum((t[0] for t in triple), ())
            S, P = numerator(w)
            assert S == d
            x, rem = divmod((z << d) - P, 3**sum(ns))
            checked += 1
            if rem:
                continue
            traj = orbit(x, d)
            assert x > 0 and traj[-1] == z and x & 1
            assert sum(t & 1 for t in traj[:-1]) == sum(ns)
            assert x not in all_x
            all_x.add(x)
        sets = defaultdict(list)
        for _, p1 in groups[0]:
            y, rem = divmod((z << s1) - p1, 3**n1)
            if not rem:
                sets[y % (3**n2)].append(y)
        actual = Counter(x % m for x in all_x)
        reverse = Counter()
        principal_count = 0
        modulus = m * 3**n3
        for a, yy in sets.items():
            y0 = yy[0]
            U = [(y - y0) // (3**n2) for y in yy]
            V = []
            for _, p2 in groups[1]:
                v, rem = divmod((y0 << s2) - p2, 3**n2)
                if not rem:
                    V.append(v)
            for u, v, pair in product(U, V, groups[2]):
                t = ((u << (s2+s3)) + (v << s3) - pair[1]) % modulus
                if t % 3**n3 == 0:
                    reverse[t // (3**n3)] += 1
                    principal_count += 1
            for E in (U,V):
                if not E:
                    continue
                K = max(modulus, max(E)-min(E))
                a0 = Counter(x % modulus for x in E)
                assert modulus*sum(t*t for t in a0.values()) <= 2*K*len(E)
        assert reverse == actual and principal_count == len(all_x)
        principal += principal_count
    print("Exact three-piece word comparisons:", checked)
    print("Integral endpoints compared in every residue:", principal)


def parity():
    checked = 0
    for v in range(8):
        for m in (1, 3, 7, 9, 15, 25):
            M = m << v
            for b in range(1, M+1):
                traj = orbit(b, v)
                r = sum(x & 1 for x in traj[:-1])
                B = (traj[-1] << v) - 3**r * b
                assert 0 <= B <= 3**r << v
                for k in range(3):
                    y = traj[-1] + k * 3**r * m
                    x, rem = divmod((y << v) - B, 3**r)
                    assert not rem and x % M == b % M
                    assert orbit(x, v)[-1] == y
                    checked += 1
    print("Exact binary-prefix reductions:", checked)


def parity_numerators():
    # Local factors 0 or 1 depending on both height and parity.
    rng = Random(3727)
    checked = 0
    for _ in range(400):
        v = rng.randrange(4)
        rs = tuple(rng.randrange(1, 4) for _ in range(3))
        ss = tuple(r+rng.randrange(4) for r in rs)
        d = v+sum(ss)
        forbidden = {(i, rng.randrange(i+1), rng.randrange(2)) for i in range(d)}
        m = rng.choice((5, 7, 11, 13, 25))
        j = rng.randrange(1, m)
        groups = [words(r, s) for r, s in zip(rs, ss)]
        chunks = []
        for k in range(3):
            factors = []
            for u, P in groups[k]:
                pos = v + sum(ss[k+1:])
                height = sum(rs[k+1:])
                bits = sum(((1,) + (0,)*(g-1) for g in u[::-1]), ())
                allowed = 1
                for b in bits:
                    if (pos, height, b) in forbidden:
                        allowed = 0
                    pos += 1
                    height += b
                C = 3**sum(rs[:k]) * (P << (v+sum(ss[k+1:])))
                factors.append((bits, allowed, C))
            assert len(factors) == len(set(P for _,_,P in factors))
            chunks.append(factors)
        leading = int(all((i,0,0) not in forbidden for i in range(v)))
        product_sum = leading
        for group in chunks:
            product_sum *= sum(weight*char(j*C, m) for _, weight, C in group)
        direct_sum = 0
        for choice in product(*chunks):
            bits = (0,)*v + sum((bits for bits, _, _ in choice[::-1]), ())
            height = C = 0
            allowed = 1
            for pos, b in enumerate(bits):
                if (pos, height, b) in forbidden:
                    allowed = 0
                height += b
                C += b*(3**(sum(rs)-height) << pos)
            assert C == sum(t[2] for t in choice)
            assert allowed == leading*choice[0][1]*choice[1][1]*choice[2][1]
            direct_sum += allowed*char(j*C,m)
            checked += 1
        assert abs(direct_sum-product_sum) < 1e-9
    print("Local weight and numerator identities checked:", checked)


if __name__ == "__main__":
    pair_check()
    grid_check()
    counts()
    parity()
    parity_numerators()
