#!/usr/bin/env python3
"""Finite coefficient tests for the inverse transfer. No third-party packages.

All comparisons are exact. Every polynomial is kept as an array indexed by
the total number of divisions. Matching every coefficient through a cutoff
tests the recurrence before substituting any value of the tilt.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as F


def inverse(v, g):
    a, r = divmod((v << g)-1, 3)
    return None if r else a


def cost(n, d):
    """Increasing function of U_n = S_n - (8/7) log_2(3) n."""
    return F(1 << (7*d), 3**(8*n))


def path_data(word):
    d, y, clocks = 0, F(0), [(0, 0)]
    for j,g in enumerate(word, 1):
        d += g
        y += F(3**(j-1), 1 << d)
        clocks.append((j,d))
    return d, y, clocks


def generate(cutoff):
    """All words with last bit one, independently of any root."""
    for d in range(1,cutoff+1):
        for n in range(1,d+1):
            for cuts in combinations(range(1,d),n-1):
                ends = (0,)+cuts+(d,)
                yield tuple(b-a for a,b in zip(ends, ends[1:]))


@lru_cache(maxsize=None)
def direct(v, n, limit, pure):
    """Count inverse paths with exactly n gaps by total d <= limit."""
    if not n:
        return Counter({0: 1})
    out = Counter()
    stack = [(v,0,0)]
    while stack:
        b, i, d = stack.pop()
        if i == n:
            out[d] += 1
            continue
        for g in range(1, limit-d-(n-i-1)+1):
            y = inverse(b,g)
            if y is None:
                continue
            if pure and (1 << (7*(d+g))) <= 3**(8*(i+1)):
                continue
            stack.append((y,i+1,d+g))
    return out


def kernel(v,n,limit,m):
    """Record prefixes from the root, before a nonnegative suffix."""
    assert 0 <= m <= n
    # m=0 selects the unconstrained first part in the full transfer.
    if m == 0:
        yield v,0,0
    stack = [(v,0,0,None if m else F(1))]
    while stack:
        b,i,d,best = stack.pop()
        if i == n:
            continue
        for g in range(1,limit-d-(n-i-1)+1):
            x = inverse(b,g)
            if x is None:
                continue
            u = cost(i+1,d+g)
            if m and u <= 1:
                continue
            minimum = best
            if i+1 >= m and (best is None or u < best):
                minimum = u
                yield x,i+1,d+g
            stack.append((x,i+1,d+g,minimum))


def record_identity():
    cases, coeffs, records, delayed, nomore, terminal3 = 0,0,0,0,0,0
    for v in range(1,35):
        for n in range(1,10):
            for m in range(n+1):
                bound = 22
                out = Counter()
                for y,j,d in kernel(v,n,bound,m):
                    rest = direct(y,n-j,bound-d,True)
                    for u,count in rest.items():
                        out[d+u] += count
                        records += count
                        delayed += (j>m)*count
                        nomore += (j==n)*count
                        terminal3 += (j==n and y%3==0)*count
                assert out == direct(v,n,bound,m>0), (v,n,m)
                coeffs += len(out)
                cases += 1
    assert delayed and nomore and terminal3
    print("record identities, nonzero totals, paths, delayed:",
          cases,coeffs,records,delayed)
    print("cut at last gap, of these terminating at a multiple of 3:",
          nomore,terminal3)


def parity_test():
    seen = set()
    count = prefix = large = 0
    for w in generate(15):
        d,y,clocks = path_data(w)
        n = len(w)
        m = 3**n
        num = int(y*(1 << d))
        b = num * pow(1 << d,-1,m) % m
        x = b
        for g in w:
            x = inverse(x,g)
            assert x is not None
        assert x == (b*(1 << d)-num)//m
        key = (d,n,num)
        assert key not in seen
        seen.add(key)
        # Read back all waiting times directly as parity runs.
        bits = []
        while len(bits)<d:
            bits.append(x%2)
            x = (3*x+1)//2 if x&1 else x//2
        assert x == b
        assert bits == [e for g in reversed(w) for e in [1]+[0]*(g-1)]
        r = (n+1)//2
        j = min(range(n-r,n+1),key=lambda i:F(1 << clocks[i][1],3**i))
        end,yo,sub = path_data(w[j:])
        assert yo <= F(n-j,3)
        assert all((1 << t) >= 3**k for k,t in sub)
        prefix += len(sub)-1
        large += d>2*n
        count += 1
    print("binary words, suffix displacement tests, totals above mean:",
          count,prefix,large)


def first_visits():
    # A bounded scan need only continue while the 2-adic product
    # denominators have at most 38 powers of two.
    paths, repeated = 0,0
    for w in range(1,801,2):
        if w%3 == 0:
            continue
        seen = defaultdict(list)
        d,n,x,C = 0,0,w,F(1)
        while d <= 38:
            weight = F(3**n,1 << d)
            assert weight == F(x,w)/C
            seen[x].append(weight)
            paths += 1
            t = 3*x+1
            s = (t & -t).bit_length()-1
            C *= F(t,t-1)
            x = t >> s
            n += 1
            d += s
        for v, arr in seen.items():
            assert arr[0] <= F(v,w)
            if len(arr)<2:
                continue
            repeated += 1
            ratio = arr[1]/arr[0]
            assert ratio <= F(3*v,3*v+1)
            assert arr == [arr[0]*ratio**j for j in range(len(arr))]
            assert sum(arr) <= F(v,w)/(1-ratio)
    print("visit weights, repeated target records:",paths,repeated)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parity_test()
    record_identity()
    first_visits()
