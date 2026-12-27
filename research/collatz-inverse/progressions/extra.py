"""Exact finite diagnostics for even moduli, selected cuts and full fibres.

Written by ChatGPT (OpenAI). Thanks to ZzxsA for supporting the work.
No asymptotic rate is inferred from this computation. Standard library only.
"""
from collections import defaultdict
from math import comb


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def orbit(x, s):
    n = 0
    for i in range(s):
        n += x % 2
        x = step(x)
    return x, n


def prefix_check():
    count = 0
    for M in range(1, 129):
        h = M & -M
        v = h.bit_length()-1
        m = M//h
        for b in range(1, M+1):
            y0, r = orbit(b, v)
            P = 3**r
            B = h*y0-P*b
            assert 0 <= B <= P*h
            for k in (0, 1, 7, 20, 103):
                x = b+k*M
                y = y0+k*P*m
                assert orbit(x, v) == (y, r)
                assert (h*y-B-P*b) % (P*m) == 0
                assert (h*y-B)//P == x
                count += 1
    return count


def good(i, n, u):
    # ln L >= u ln(2)/64 and n >= u/16 for a finite test.
    return 16*n >= u and 2**(i*64) >= 2**u * 3**(n*64)


def selected(x, K):
    v = (x & -x).bit_length()-1
    if 2*v > K:
        return None
    u = K-v
    y = z = x >> v
    n = 0
    ans = None
    for i in range(1, u+1):
        n += z % 2
        z = step(z)
        if good(i, n, u) and (z-u)*2**i <= 3**n*y:
            ans = (v, i, n, z)
    return ans


def inverse(z, n, j):
    # All n complete gaps of total j. Generate independently of the cut.
    if n == 0:
        if j == 0:
            yield z
        return
    if z % 3:
        for g in range(1, j-n+2):
            y, r = divmod((z << g)-1, 3)
            if not r:
                yield from inverse(y, n-1, j-g)


def ceil_div(a, b):
    return -(-a//b)


def cut_check(K):
    a, b = (1 << K)+71, (2 << K)-25
    cells = defaultdict(list)
    for x in range(a, b):
        key = selected(x, K)
        if key:
            cells[key].append(x)
    total = cuts = truncations = 0
    for (v, j, n, z), starts in cells.items():
        u = K-v
        low = max(ceil_div(a, 2**v), ceil_div((z-u)*2**j, 3**n))
        high = min(ceil_div(b, 2**v), (z*2**j)//3**n+1)
        h0 = high
        w = z
        p = n
        for i in range(j+1, u+1):
            p += w % 2
            w = step(w)
            if good(i, p, u):
                high = min(high, ceil_div((w-u)*2**i, 3**p))
                cuts += 1
        truncations += high < h0
        gen = sorted(2**v*y for y in inverse(z, n, j) if low <= y < high)
        assert gen == starts
        total += len(gen)
    assert total and (K < 13 or cuts >= truncations > 0)
    return len(cells), total, cuts, truncations


def fibre_check(s):
    w = 1 << s
    offsets = defaultdict(list)
    counts = [0]*(s+1)
    total_offset = 0
    for x in range(1, w+1):
        z, n = orbit(x, s)
        q = 3**n
        C = w*z-q*x
        total_offset += C
        counts[n] += 1
        assert 0 <= C < w*q and 1 <= z <= 2*q
        offsets[n, z % q].append((x, C))
    assert 4*total_offset == s*w*w
    assert counts == [comb(s, n) for n in range(s+1)]
    members = pairs = 0
    for (n, r), row in offsets.items():
        q = 3**n
        lo = r if r else q
        for z in (lo, lo+q):
            ys = []
            for x, C in row:
                y, rem = divmod(w*z-C, q)
                assert rem == 0 and y > 0 and (y-x) % w == 0
                assert orbit(y, s) == (z, n)
                ys.append(y)
                members += 1
            assert len(set(ys)) == len(row)
            for x, C in row:
                z0 = (q*x+C)//w
                y0 = (w*z-C)//q
                for y in ys:
                    k = y-y0
                    assert orbit(x+k, s) == (z0, n)
                    assert orbit(x+k-3*w, s) == (z0-3*q, n)
                    pairs += 1
    assert members == 2*w
    return members, pairs



def renewal_check():
    # Compare direct first visits with the exact even/odd decomposition.
    from functools import lru_cache
    from collections import Counter

    checked = 0
    for y in (1, 2, 5, 7, 8, 19, 23, 27, 73, 101, 256):
        @lru_cache(None)
        def hit(x):
            if x == y:
                return 0, 0
            if x == 1 and y != 2:
                return None
            a = hit(step(x))
            return (a[0]+1, a[1]+x%2) if a is not None else None

        for Z in (27, 256, 1023, 4000):
            for q in (1, 2, 3, 5, 6, 11):
                def table(it, dt, dn):
                    return Counter(((a[0]+dt) % q, (a[1]+dn) % q)
                                   for x in it if (a := hit(x)) is not None)

                direct = table(range(1, Z+1), 0, 0)
                formula = table(range(1, Z//2+1), 1, 0)
                formula.update(table(range(2, (3*Z+1)//2+1, 3), 1, 1))
                if y <= Z:
                    formula.subtract(table([step(y)], 1, y%2))
                    formula[(0, 0)] += 1
                assert direct == +formula
                assert min(formula.values(), default=0) >= 0
                checked += q*q
    return checked


if __name__ == '__main__':
    print('two-clock renewal entries', renewal_check())
    print("prefix reconstructions", prefix_check())
    print("K, cut cells, starts, later tests, tightened intervals")
    for K in range(9, 16):
        print(K, *cut_check(K))
    print("s, full fibre members over the double range, ordered translations")
    for s in range(1, 15):
        print(s, *fibre_check(s))
