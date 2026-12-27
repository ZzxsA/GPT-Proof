"""Audit entropy identities on a periodic non-iid Markov source.

All probability tables are enumerated as integer weights. The entropy
identities are compared numerically after enumeration. No asymptotic
inference uses these finite examples.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import log, fsum
from statistics import mean


def entropy(c):
    n = sum(c.values())
    return log(n) - fsum(v * log(v) for v in c.values() if v) / n


def row(g, weights):
    for shift, c in enumerate(weights):
        pos = ((g - 1) // 2 + shift) % len(weights)
        yield 2 * pos + (2 if g % 2 else 1), c


def code(W):
    s = P = 0
    for j, g in enumerate(W):
        P = (P << g) + 3**j
        s += g
    mod = 3**len(W)
    b = (P * pow(2, -s, mod)) % mod
    C, rem = divmod((b << s) - P, mod)
    assert rem == 0 and 0 < C < 1 << s
    return b, s, C


def run(weights, n=4, M=4, k=2):
    @lru_cache(None)
    def tail(g, d):
        c = Counter()
        if d == 0:
            return Counter({0: 1})
        for z, w in row(g, weights):
            inv = pow(2, -z, 3**d)
            for v, a in tail(z, d-1).items():
                c[(inv * (1+3*v)) % (3**d)] += w*a
        return c

    @lru_cache(None)
    def words(g, d):
        if d == 0:
            return (((), 1),)
        return tuple(((h,) + W, c*w) for h, c in row(g, weights)
                     for W, w in words(h, d-1))

    states = tuple(range(1, 1 + 2*len(weights)))
    D = [mean(entropy(tail(g, l)) for g in states)
         for l in range(n+M+k+1)]
    inc = [b-a for a, b in zip(D, D[1:])]
    assert inc[0] < 1e-10
    assert all(b >= a-1e-10 and b <= log(3)+1e-10
               for a, b in zip(inc, inc[1:]))
    print("weights", weights, "h", round(entropy(Counter(dict(enumerate(weights)))), 7))
    print("increments", ', '.join(f'{d:.6f}' for d in inc))
    full = M+k-1
    mod = 3**full
    sample = []
    used = {}
    for prev in states:
        for W, w in words(prev, n):
            b, s, C = code(W)
            assert used.setdefault((b, s, C), W) == W
            for Z, a in tail(W[-1], full).items():
                V = (Z-C) % mod
                sample.append(((prev,b,s),C,V,Z,w*a))
    print("projected rows", len(sample), "distinct encodings", len(used))

    def ent(fn):
        c=Counter()
        for B,C,V,Z,a in sample:
            c[fn(B,C,V,Z)] += a
        return entropy(c)

    hA=ent(lambda b,c,v,z:b)
    hC=ent(lambda b,c,v,z:(b,c))
    hV=ent(lambda b,c,v,z:(b,v))
    hCV=ent(lambda b,c,v,z:(b,c,v))
    MI=hC+hV-hCV-hA
    # H(([Z_{-n}]_{n+f})|F_-n) - H(([Z_{-n}]_n)|F_-n)
    # is an upper bound for H([V]_f | B,s), by conditioning on s.
    assert -1e-10 <= MI <= D[n+full]-D[n]-D[full]+1e-9
    kls=[0.,0.]
    upper=0.
    for m in range(M):
        p=3**m
        r=3**(m+k)
        lo=ent(lambda b,c,v,z:(b,c%p))
        wh=ent(lambda b,c,v,z:(b,c%r))
        small=ent(lambda b,c,v,z:(b,c%p,v%p))
        joint=ent(lambda b,c,v,z:(b,c%r,v%r))
        only=ent(lambda b,c,v,z:(b,c%p,v%r))
        added=ent(lambda b,c,v,z:(b,c%p,v%p,z%r))
        refined=ent(lambda b,c,v,z:(b,c,v%r))-ent(lambda b,c,v,z:(b,c,v%p))
        assert abs(refined-(D[m+k]-D[m])) < 2e-9
        assert added-small <= ent(lambda b,c,v,z:z%r)-ent(lambda b,c,v,z:z%p)+2e-9
        kl1=wh-lo+only-joint
        kl2=only-small-refined
        assert min(kl1,kl2) >= -2e-9
        kls[0]+=kl1; kls[1]+=kl2
        upper+=ent(lambda b,c,v,z:z%r)-ent(lambda b,c,v,z:z%p)-refined
    assert max(kls)<=k*MI+2e-8
    assert upper<=k*(ent(lambda b,c,v,z:z)-D[full])+2e-8
    print("KL sums", [round(x,8) for x in kls], "bound", round(k*MI,8))
    print("entropy difference upper",round(upper,8))
    print("PASS")


if __name__=="__main__":
    run((5, 2, 1, 1))
    run((20, 2, 1, 1))
