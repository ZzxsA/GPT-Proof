"""Finite tests of conditional spectral propagation in Sections 6 and 7.

A signed residue difference is formed as 3 times the count on a
child minus the count in the parent. All comparisons are exact.
"""
from collections import Counter
from itertools import product
from math import comb
from functools import lru_cache


def offset(bits, sign, Q, z=0):
    inv2 = (Q+1)//2
    for w in bits:
        z = ((1+2*w)*z+sign*w)*inv2 % Q
    return z


@lru_cache(None)
def profile(i, sign, k):
    Q = 3**k
    return Counter((sum(w), offset(w, sign, Q)) for w in product((0,1), repeat=i))


def block_checks():
    equations = lifted = 0
    for sign in (1,-1):
        for i in range(2, 10):
            for b in range(1, 4):
                k, Q = 2*b, 3**(2*b)
                merged = Counter()
                for (j, z), size in profile(i, sign, k).items():
                    for e in product((0,1), repeat=b):
                        a = sum(e)
                        merged[j+a, offset(e, sign, Q, z)] += size
                        base = z % (Q//3**a)
                        images = sorted(offset(e, sign, Q*3**a, base+h*(Q//3**a))
                                        for h in range(3**a))
                        assert images == [offset(e, sign, Q, z)+h*Q for h in range(3**a)]
                        lifted += 1
                assert merged == profile(i+b, sign, k)
                equations += 1
    print('Merged conditional profiles:', equations)
    print('Uniform high-trit lifts:', lifted)


def gap_checks():
    totals = terms = 0
    for sign in (1,-1):
        for i in range(1, 14):
            for ell in range(1, min(4,i)+1):
                Q = 3**ell
                small = Q//3
                raw = Counter()
                for bits in product((0,1), repeat=i):
                    j = sum(bits)
                    if j < ell:
                        continue
                    indices = [i-u for u in range(i) if bits[u]][::-1]
                    z = sign*sum(3**a*pow(2, -s, Q) for a,s in enumerate(indices[:ell])) % Q
                    assert z == offset(bits, sign, Q)
                    # Count each reversed ell-gap prefix just once.
                    if j == ell:
                        raw[indices[-1],z] += 1
                    terms += 1
                # The remaining j-ell gaps and the unused initial zeros
                # are precisely a free binary word of length i-s.
                convolved = Counter()
                for (s,z), c in raw.items():
                    for j in range(ell,i-s+ell+1):
                        convolved[j,z] += comb(i-s,j-ell)*c
                assert convolved == {k:v for k,v in profile(i,sign,ell).items() if k[0] >= ell}
                parent = profile(i,sign,ell-1)
                signed = sum(abs(3*convolved[j,z]-parent[j,z%small])
                             for j in range(ell,i+1) for z in range(Q))
                # Sum of absolute differences before convolution.
                raw_parent = Counter()
                for (s,z), c in raw.items():
                    raw_parent[s,z%small] += c
                before = sum(2**(i-s)*abs(3*raw[s,z]-raw_parent[s,z%small])
                             for s in range(ell,i+1) for z in range(Q))
                assert signed <= before
                totals += 1
    print('Stopped prefix / signed convolution tests:', totals)
    print('Full word / gap identities:', terms)


if __name__ == '__main__':
    block_checks()
    gap_checks()
