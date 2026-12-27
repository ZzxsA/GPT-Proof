"""Finite checks of the cut, inverse reconstruction, weights and rate.
Python 3.10+. Nothing here certifies an asymptotic estimate.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from decimal import Decimal as D, getcontext

getcontext().prec = 60
K = 18
X = 4096
MAX_X = 2*X


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def passage(x, floor):
    path = [x]
    while path[-1] > floor:
        path.append(step(path[-1]))
        assert len(path) < 1000
    return path


def cut(path):
    # Maximize 2^(7 j) / 3^(8 J_j) exactly.
    k = count = chosen = 0
    for j in range(1, len(path)):
        count += path[j-1] % 2
        assert 2**(7*(j-k)) != 3**(8*(count-chosen))
        if 2**(7*(j-k)) > 3**(8*(count-chosen)):
            k, chosen = j, count
    return k


def encode(path, k):
    v = 0
    while v < k and path[v] % 2 == 0:
        v += 1
    boundaries = [k]+[i for i in reversed(range(v, k)) if path[i] % 2]
    return v, tuple(a-b for a, b in zip(boundaries, boundaries[1:]))


def words(y, floor):
    # Inverse search independent of the forward maximization.
    def visit(z, word, cost):
        for v in range(K-cost+1):
            x = z << v
            if X <= x < MAX_X:
                yield x, v, word
        t = 2*z
        for gap in range(1, K-cost+1):
            if t % 3 == 1 and (t-1)//3 > floor:
                if 2**(7*(cost+gap)) > 3**(8*(len(word)+1)):
                    yield from visit((t-1)//3, word+(gap,), cost+gap)
            t *= 2
    yield from visit(y, (), 0)


def verify(x, v, w, y):
    z, s, offset = y, 0, F(0)
    for j, g in enumerate(w, 1):
        z, remainder = divmod((z << g)-1, 3)
        assert remainder == 0 and z % 2 == 1
        s += g
        assert 2**(7*s) > 3**(8*j)
        offset += F(3**(j-1), 2**s)
        assert F(2**s, 3**j)*(y-offset) == z
    assert z << v == x
    eu = F((2**(s+v))*y, (3**len(w))*X)
    assert eu*(1-offset/y) == F(x, X)
    assert F(1, 2**v*y)*eu*F(3**len(w), 2**s) == F(1, X)
    return (v, len(w), s, y)


def run():
    sample = small = gaps = empty = slots = 0
    for floor in [1, 8, 27, 64, 123, 256, 911, 2047, 3073, 4095]:
        forwards, backwards, grouped = {}, {}, defaultdict(int)
        for x in range(X, MAX_X):
            path = passage(x, floor)
            k = cut(path)
            y = path[k]
            assert cut(path[k:]) == 0 and 2*y > floor
            v, w = encode(path, k)
            assert v + sum(w) == k
            key = verify(x, v, w, y)
            gaps += len(w)
            sample += 1
            if k <= K:
                forwards[x] = (y, v, w)
                grouped[key] += 1
                small += 1
                empty += int(not w)
        for y in range(floor//2+1, MAX_X):
            if cut(passage(y, floor)) == 0:
                for x, v, w in words(y, floor):
                    assert x not in backwards
                    backwards[x] = (y, v, w)
        assert forwards == backwards
        for (v, n, s, y), size in grouped.items():
            if n:
                assert size <= comb(s-1, n-1)
            else:
                assert size == 1 and s == 0
        slots += len(grouped)
    print('Forward cuts checked:', sample)
    print('Restricted inverse gap identities:', gaps)
    print('Independent inverse reconstructions through time', K, ':', small)
    print('Empty gap words in that range:', empty)
    print('Nonempty (v,n,d,y) count cells:', slots)


def rate():
    # Check the curvature and the lattice integral constant numerically.
    ln2, b = D(2).ln(), D(3).ln()
    mu = ln2-b/2
    variance = b*b/(4*mu**3)
    for sign in (-1, 1):
        for k in range(3, 16):
            t = 1/mu+sign*D(10)**(-k)
            p = (ln2-1/t)/b
            f = t*(ln2+p*p.ln()+(1-p)*(1-p).ln())
            ratio = 2*f*variance*D(10)**(2*k)
            assert abs(ratio-1) < D(10)**(-k)
    for u in [D(1)/10, D(1)/3, D(1)/2, D(7)/8]:
        left = -(1-u).ln()
        assert abs((left+ln2).exp()-left.exp()-1/(1-u)) < D('1e-55')
    print('Curvature tests: 26. Phase integral tests: 4.')


if __name__ == '__main__':
    run()
    rate()

def residues():
    cases = 0
    for m in range(1, 7):
        bins = [0]*(m+1)
        pairs = set()
        for x in range(6**m):
            y = x
            word = 0
            for i in range(m):
                e = y % 2
                word += e << i
                y = (3*y + 1)//2 if e else y//2
            pairs.add((word, x % 3**m))
            bins[word.bit_count()] += 1
        assert len(pairs) == 6**m
        for a,b in ((3,7), (1,2), (17,31)):
            weights = [a**j*(b-a)**(m-j) for j in range(m+1)]
            total = sum(c*w for c,w in zip(bins,weights))
            assert total == (b*3)**m
            dist = sum(c*abs(w*(6**m)-total) for c,w in zip(bins,weights))
            tv = F(dist, 2*total*6**m)
            alt = sum(comb(m,j)*abs(F(w,b**m)-F(1,2**m)) for j,w in enumerate(weights))/2
            assert tv == alt and (tv == 0) == (2*a == b)
            cases += 6**m
    print('Tilted residue class and binomial comparisons:', cases)


if __name__ == '__main__':
    residues()
