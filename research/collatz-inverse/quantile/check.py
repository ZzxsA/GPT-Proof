"""Exact finite tests for the translated first-passage argument.

Compare a forward computation with inverse trees on several intervals.
Then compare each odd class over full parity periods to the fair law.
Use exp(A) as a rational number to avoid logarithms.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

assert __debug__


def bits(x, K):
    w = []
    for _ in range(K):
        r = x % 2
        x = (x if not r else 3*x+1)//2
        w.append(r)
    return tuple(w)


def stages(w):
    ratios = [F(1)]
    for r in w:
        ratios.append(2*ratios[-1]/(1+2*r))
    return ratios


def record(w, den):
    # eta = 1/den. Compare exp(den*A_j - j*ln 2).
    odd = 0
    k, best = 0, F(1)
    for i, r in enumerate(w, 1):
        odd += r
        score = F(2**((den-1)*i), 3**(den*odd))
        assert score != best
        if score > best:
            best, k = score, i
    return k


@lru_cache(None)
def label(w, m, den):
    K = len(w)
    ratios = stages(w)
    t = next((j for j, v in enumerate(ratios) if v >= m), None)
    horizon = K if t is None else t-1
    k = record(w[:horizon], den)
    A = ratios[k]
    assert A < m
    assert all(r < A for r in ratios[:k])
    v = next((i for i in range(k) if w[i]), k)
    return int(t is not None), k, sum(w[:k]), v, (K if t is None else t)-k


def inverse_words(K, den):
    # Enumerate all admissible backwards parity words to a variable root.
    # Each yielded pair (scale, shift) represents x=scale*y-shift.
    def extend(k, n, v, scale, shift, gaps):
        assert scale == F(2**k, 3**n)
        assert k == 0 or scale**den > 2**k
        assert 0 <= shift/scale <= F(2*den, 3)
        yield k, n, v, scale, shift, gaps
        if k == K:
            return
        yield from extend(k+1, n, v+1, 2*scale, 2*shift, gaps)
        if (2*scale/3)**den > 2**(k+1):
            yield from extend(k+1, n+1, 0, 2*scale/3, (2*shift+1)/3,
                              gaps+(v+1,))
    yield from extend(0, 0, 0, F(1), F(0), ())


def inverse_interval(X, H, K, m, den):
    out = {}
    for k, n, v, scale, shift, gaps in inverse_words(K, den):
        # Sum over compatible y in the exact interval. Each step is integral
        # if and only if the endpoint is, equivalently y has one trit address.
        addr = shift/scale
        prod3 = 3**n
        y0 = (addr.numerator * pow(addr.denominator, -1, prod3)) % prod3
        L = (X-H+shift)//scale+1
        U = (X+shift)//scale
        assert L >= 1
        for y in range(L+(y0-L) % prod3, U+1, prod3):
            x = scale*y-shift
            assert x.denominator == 1
            x = int(x)
            assert X-H < x <= X
            assert F(X-H)/scale < y <= F(X)/scale + F(2*den, 3)
            z = y
            for g in gaps:
                z, rem = divmod((2**g)*z-1, 3)
                assert not rem and z > 0 and z % 2
            assert 2**v*z == x
            if scale >= m:
                continue
            after = stages(bits(y, K-k))
            offset = next((j for j, r in enumerate(after) if scale*r >= m), None)
            last = K-k if offset is None else offset-1
            if any(after[i]**den >= 2**i for i in range(1, last+1)):
                continue
            assert x not in out
            out[x] = (int(offset is not None), k, n, v, K-k if offset is None else offset)
    return out


def check_translations():
    total, crossings, at_end = 0, 0, 0
    for K, den, m in [(9, 8, F(2)), (11, 16, F(13, 5)), (12, 50, F(5))]:
        for H, top in [(391, 391), (789, 3001), (1024, 2**140+13**31)]:
            inverse = inverse_interval(top, H, K, m, den)
            direct = {x: label(bits(x, K), m, den) for x in range(top-H+1, top+1)}
            assert inverse == direct
            total += H
            crossings += sum(v[0] for v in direct.values())
            at_end += sum(v[-1] == 0 for v in direct.values())
    assert crossings and at_end
    print("Translated starts / crossings / records at horizon:", total, crossings, at_end)


def check_classes():
    K, den, m = 10, 8, F(17, 6)
    fair = Counter(label(w, m, den) for w in product([0, 1], repeat=K))
    first = 2**90+7
    count = 0
    for q in (1, 3, 5, 9, 15):
        for l in range(q):
            start = first+(l-first) % q
            actual = Counter(label(bits(start+j*q, K), m, den) for j in range(2**K))
            assert actual == fair
            count += 1
    print("Odd residue classes matching fair labels over a full period:", count)


if __name__ == "__main__":
    assert bits(2, 3) == (0, 1, 0)
    assert record((0, 1, 0), 8) == 3
    assert label((0, 1, 0), F(2), 8) == (1, 0, 0, 0, 1)
    check_translations()
    check_classes()
