"""Exact checks of records, integer targets and numerical ranges. Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def good(odds, size):  # (1-eta) size < log_2(3) odds, eta=1/8
    return 2**(7*size) < 3**(8*odds)


def is_record(w):
    return all(good(j, sum(w[-j:])) for j in range(1, len(w)+1))


def is_restricted(w):
    return all(not good(j, sum(w[:j])) for j in range(1, len(w)+1))


def check_words():
    decompositions = arrivals = records = 0
    for n in range(1, 6):
        direct, split = Counter(), Counter()
        # Fixed finite alphabet and full list of compatible target residues.
        for w in product(range(1, 5), repeat=n):
            s = sum(w)
            num = sum((3**j) << (s-sum(w[:j+1])) for j in range(n))
            modulus = 3**n
            y = (num * pow(2, -s, modulus)) % modulus
            root = y + modulus
            x, rem = divmod((root << s)-num, modulus)
            assert rem == 0 and x > 0 and x % 2
            current, odds, forward_ok = x, 0, True
            gaps = []
            for t in range(1, s+1):
                if current % 2:
                    gaps.append(0)
                    odds += 1
                gaps[-1] += 1
                current = step(current)
                forward_ok &= good(odds, t)
            assert tuple(reversed(gaps)) == w and current == root
            assert forward_ok == is_record(w)
            records += forward_ok
            assert x*3**n <= root << s
            arrivals += 1
            for j in range(n+1):
                direct[y, w[:j]] += F(3**n, 2**s)
            decompositions += sum(is_record(w[:i]) and is_restricted(w[i:])
                                  for i in range(n+1))
        for i in range(n+1):
            for a in product(range(1, 5), repeat=i):
                if not is_record(a):
                    continue
                for b in product(range(1, 5), repeat=n-i):
                    if not is_restricted(b):
                        continue
                    w = a+b
                    z = 0
                    for e in reversed(w):
                        z = (1+3*z)*pow(2, -e, 3**n) % 3**n
                    for j in range(n+1):
                        split[z, w[:j]] += F(3**i, 2**sum(a))*F(3**(n-i), 2**sum(b))
        assert direct == split
    assert decompositions == arrivals
    print("Record decompositions with all prefix marks:", decompositions)
    print("Terminal records among the tested words:", records)


def cover():
    checked = 0
    for size in (7, 13, 50, 137, 256):
        interval = set(range(1, size+1))
        image = interval
        for length in range(1, 33):
            image = set(map(step, image))
            deleted, codes = set(), {}
            for start in image:
                # The first return from an image point controls all sites in
                # the original interval strictly between start and return.
                path = [start]
                while True:
                    y = step(path[-1])
                    if y in image:
                        break
                    # For these finite examples stop if the orbit has closed
                    # outside the image. No intervening point can be in I.
                    if y in path:
                        assert not (set(path[1:]) & interval)
                        break
                    path.append(y)
                for t, z in enumerate(path):
                    if z in interval:
                        deleted.add(z)
                        if t:
                            dist = len(path)-t
                            assert 1 <= dist <= length
                            assert codes.setdefault((start, dist), z) == z
            assert len(deleted) <= (length+1)*len(image)
            for z in interval:
                y = z
                for i in range(90):
                    if i >= length and y in interval:
                        assert y in deleted
                    y = step(y)
            checked += 1
    print("Finite return cover checks:", checked)


def logs(x):
    assert 1 <= x <= 3
    z = F(x-1, x+1)
    a = 2*sum(z**(2*i+1)/(2*i+1) for i in range(35))
    return a, a + 2*z**71/(71*(1-z*z))


def ranges():
    l2, h2 = logs(2)
    l3, h3 = logs(3)
    lo, hi = l3/h2, h3/l2
    v0, v1 = 1-hi/2, 1-lo/2
    assert F(272838, 10**7) < v0/(1+v0)*(1-4/(3*lo))
    assert v1/(1+v1)*(1-4/(3*hi)) < F(272839, 10**7)
    # Rational decimal bracketing, to limit denominator growth in the series.
    p0, p1 = F(6309297535, 10**10), F(6309297536, 10**10)
    assert p0 < 1/hi < 1/lo < p1
    lower = (p1*logs(1/p1)[0]+(1-p1)*logs(1/(1-p1))[0])/h2
    upper = (p0*logs(1/p0)[1]+(1-p0)*logs(1/(1-p0))[1])/l2
    assert F(94995, 10**5) < lower < upper < F(94996, 10**5)
    assert F(6521, 200000) < F(4765, 10**5) < (1-upper)/(2-upper)
    assert (1-lower)/(2-lower) < F(4766, 10**5)
    print("Rational entropy and exponent enclosures verified.")


if __name__ == "__main__":
    assert __debug__
    check_words()
    cover()
    ranges()

