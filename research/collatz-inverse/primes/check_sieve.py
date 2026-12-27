"""Exact finite checks for the valuation and binary prefix comparisons."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def trajectory(x, sign, t):
    word = j = 0
    for i in range(t):
        a = x % 2
        j += a
        word |= a << i
        x = (x * (1 + 2*a) + sign*a)//2
    return word, j, x


def reflection():
    checked = 0
    for t in range(1, 14):
        for x in range(1, 1+(1 << t)):
            word, j, z = trajectory(x, -1, t)
            assert trajectory((2 << t)-x, 1, t) == (word, j, 2*3**j-z)
            checked += 1
    print('Reflections:', checked)


def band(k, count):
    u = sum((-1)**i*comb(count, i) for i in range(0, k+1))
    lower = u-comb(count, k)
    assert lower <= int(count == 0) <= u
    return u, lower


def sieve():
    checked = 0
    for k in range(1, 5):
        for v in product(range(14), repeat=3):
            bands = [band(2*(k+i), c) for i, c in enumerate(v)]
            u = prod(a for a,b in bands)
            lower = u-sum((a-b)*prod(c for j,(c,d) in enumerate(bands) if j!=i)
                          for i,(a,b) in enumerate(bands))
            assert lower <= int(sum(v)==0) <= u
            checked += 1
    print('Three-band Bonferroni comparisons:', checked)


def count_distance():
    checked = 0
    for t in range(1, 13):
        for b in range(t+1):
            counts = Counter((w % (1 << b),w.bit_count()) for w in range(1 << t))
            tv = sum(abs(F(counts[w,a],2**t)-F(comb(t,a),2**(t+b)))
                     for w in range(1 << b) for a in range(t+1))/2
            joint = F()
            for j in range(b+1):
                for a in range(t+1):
                    ways = comb(t-b,a-j) if j <= a <= t-b+j else 0
                    joint += comb(b,j)*abs(F(ways,2**t)-F(comb(t,a),2**(t+b)))
            assert joint == 2*tv
            checked += 1
    print('Exact prefix and count distances:', checked)


def divisors():
    checked = 0
    for l in range(1, 7):
        for m in (1,3,7,9,15,25,27):
            width = 6*m*2**l
            for sign in (-1, 1):
                paths = {}
                for x in range(m, width+1, m):
                    w,j,z = trajectory(x,sign,l)
                    paths.setdefault(w, []).append(z)
                assert len(paths) == 2**l
                for w,zs in paths.items():
                    assert len(zs) == 6
                    assert all(y-x == m*3**w.bit_count() for x,y in zip(zs,zs[1:]))
                    checked += 1
    print('Parity prefixes on odd multiples:', checked)


if __name__ == '__main__':
    reflection()
    sieve()
    count_distance()
    divisors()
