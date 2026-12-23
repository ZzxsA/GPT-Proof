"""Finite checks for the finite Collatz prediction draft. Python 3.10+, standard library."""
from math import comb, gcd
from random import Random


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def word(x, n):
    p = 0
    for i in range(n):
        p |= (x & 1) << i
        x = T(x)
    return p, x


def inverse(p, n):
    mod = 1 << n
    val = s = 0
    for j in range(n):
        if (p >> j) & 1:
            s += 1
            val -= (1 << j) * pow(3, -s, mod)
    return val % mod


def fresh(x, n):
    # Strip all primes from the old product and 6, without factoring.
    old = 6
    ans = 0
    for i in range(n):
        old *= x
        x = T(x)
        y = x
        while (g := gcd(y, old)) != 1:
            y //= g
        ans |= (y > 1) << i
    return ans


def boundary(x, n):
    # West edge after n columns. None denotes S. Top row is first.
    col = [None] * n
    for j in range(n):
        bit = (x >> j) & 1
        for i, east in enumerate(col):
            if east is None:
                if bit:
                    col[i], bit = 2, 0
                break
            col[i], bit = divmod(3*bit+east, 2)
    return col


def check(b):
    B = 1 << b
    h = (b + 1)//2
    w = b.bit_length() + 2
    W = 1 << w
    invw = [inverse(p, w) for p in range(W)]
    vals = [0]*B
    codes = set()
    for x in range(B):
        p, z = word(x, b)
        codes.add(p)
        s = p.bit_count()
        vals[x] = int(s >= h)
        assert inverse(p, b) == x
        diff = (inverse(p | B, b+2) - inverse(p, b+2)) % (4*B)
        assert diff == B*(1 if s%2 == 0 else 3)
        u, v = word(x+B, b)
        assert p == u and v-z == 3**s
        assert (invw[word(v,w)[0]]-invw[word(z,w)[0]]) % W == pow(3,s,W)
        col = boundary(x, b)
        assert col == [z//(3**j)%3 for j in reversed(range(s))] + [None]*(b-s)
        if x >= B//2:
            assert 3**s <= 2*z < 2*3**s
    assert len(codes) == B
    assert len({pow(3, s, W) for s in range(b+1)}) == b+1
    infnum = sum(vals[x] != vals[x^(1<<j)] for x in range(B) for j in range(b))
    lbnum = 2*b*comb(b-1, h-1)
    assert infnum >= lbnum
    # Canonical inputs with a forced leading one, two-coordinate influence.
    if b >= 3:
        C = B//2
        for j in range(0,b-2,2):
            v = sum(vals[x] != vals[x^(1<<i)] for i in (j,j+1) for x in range(C,B))
            assert v >= 4*comb(b-3,h-2)
    # A single common prefix for all suffixes of the given length.
    rng = Random(1729+b)
    U = 1 << (12*b)
    for attempt in range(1,257):
        a = rng.randrange(U, 2*U)
        if all(fresh((a<<b)+x, b) == word(x,b)[0] for x in range(B)):
            break
    else:
        raise AssertionError('No common prefix found in the sample')
    print(f'{b:2d}  {B:6d}  {infnum/B:9.6f}  {lbnum/B:9.6f}   {attempt:2d}   {a}')


def check_or(m):
    # Short circuit the OR for positive cases. In negative cases, the final
    # division is even for every lift by (1), and we also spot-check four.
    for x in range(1<<m):
        last = word(x,m)[0] >> (m-1)
        limit = (m+2)**4 if last else 4
        assert bool(last) == any(fresh((r<<m)+x,m) >> (m-1) for r in range(1,limit+1))


def rank_mod(matrix, p=1000003):
    # Nonzero minor mod p gives a real rank lower bound.
    rows = [r[:] for r in matrix]
    r = 0
    for c in range(len(rows[0])):
        i = next((i for i in range(r,len(rows)) if rows[i][c] % p), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        u = pow(rows[r][c], -1, p)
        for i in range(r+1, len(rows)):
            v = rows[i][c]*u % p
            rows[i] = [(a - v*b) % p for a,b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def check_rank(k):
    s = k//2
    rows = []
    zset = set()
    for u in range(1<<s):
        gaps = [1 + ((u>>i)&1) for i in range(s)]
        j = k - sum(gaps)
        p = 0
        for g in gaps:
            p |= 1 << j
            j += g
        x = inverse(p, k)
        z = word(x, k)[1]
        assert z < (1<<k)
        zset.add(z)
        rows.append([1-2*(word(x+(y<<k), 2*k)[1]&1) for y in range(1<<(k+1))])
    assert len(zset) == 1<<s
    assert rank_mod(rows) == 1<<s


if __name__ == '__main__':
    print(' b   inputs     I(maj)      lower   tries  common_high_part')
    for b in range(1, 15):
        check(b)
    for m in range(1, 12):
        check_or(m)
    for k in range(2, 11):
        check_rank(k)
    print('All finite checks passed, including the selected rows for k=2,...,10.')
