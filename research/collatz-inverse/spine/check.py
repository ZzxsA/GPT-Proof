"""Finite posterior split and tilted-transfer checks. Python 3.9+, assertions on."""
from fractions import Fraction as F

DEPTH = 5


def extend(weights, base):
    """Given Haar densities at depth m, apply the affine maps F_e outward.
    The total probability of an exponent class is exact for the geometric
    law (base-1)*base**(-e), e>=1.
    """
    size = 3*len(weights)
    period = 2*len(weights)
    result = [F(0)]*size
    inv2 = pow(2, -1, size)
    for e in range(1, period+1):
        p = F((base-1)*base**(period-e), base**period-1)
        slope = pow(inv2, e, size)
        for z, f in enumerate(weights):
            result[(1+3*z)*slope % size] += 3*p*f
    assert sum(result) == 3*sum(weights)
    return result


def posterior_step(f, previous):
    """Pull back the leading gap, keeping all suffix split depths.
    previous[k](y) is the squared suffix density times its split probability.
    """
    size, period = 3*len(f), 2*len(f)
    out = [[F(0)]*size for _ in range(1+len(previous))]
    new = [F(0)]*size
    for x in range(size):
        for e in range(1, period+1):
            y, rem = divmod((pow(2, e, size)*x-1) % size, 3)
            if rem:
                continue
            new[x] += F(3*2**(period-e), 2**period-1)*f[y]
            # Sum of squares of the distinct branch coefficients.
            # Squaring the sum over an exponent class would merge different letters.
            sq = F(9*4**(period-e), 4**period-1)
            for k, row in enumerate(previous):
                out[k+1][x] += sq*row[y]
        out[0][x] = new[x]**2 - sum(row[x] for row in out[1:])
        assert out[0][x] >= 0
    return new, out


def check():
    densities = [[F(1)]]
    splits = [[F(1)]]
    comparisons, tests = 0, 0
    for n in range(1, DEPTH+1):
        old = densities[-1]
        f, splits = posterior_step(old, splits)
        assert f == extend(old, 2)
        assert sum(splits[0])/len(f) == (sum(x*x for x in f)/len(f)
                                         -sum(x*x for x in old)/len(old))
        assert all(sum(row[i] for row in splits) == x*x for i, x in enumerate(f))
        for k, row in enumerate(splits):
            rev = sources[n-k] if k else row
            for _ in range(k):
                rev = extend(rev, 4)
            assert row == rev
            comparisons += len(f)
        sources.append(splits[0])
        for earlier in densities:
            step = len(earlier)
            assert all(sum(f[i::step]) == y*(len(f)//step)
                       for i, y in enumerate(earlier))
            for M in (F(5, 4), F(2), F(3), F(4)):
                loss = gain = F(0)
                for i, x in enumerate(f):
                    y = earlier[i % step]
                    if y > M >= x:
                        loss += M-x
                    if y > M and x > y:
                        gain += x-y
                assert loss <= gain
                tests += 1
        densities.append(f)
    print("Exact finite ternary quotients through depth", DEPTH)
    print("Split-length and residue entries:", comparisons)
    print("Conditional-expectation tests:", tests)


if __name__ == "__main__":
    assert __debug__
    sources = [[F(1)]]  # At depth zero the two empty words agree.
    check()

