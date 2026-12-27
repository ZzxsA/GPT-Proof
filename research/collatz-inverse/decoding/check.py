#!/usr/bin/env python3
"""Exact finite checks for Decoding Collatz inverse paths.

Standard library only. This tests finite identities, not almost-sure
uniqueness, not the decay exponent, and not the Collatz conjecture.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, floor


def T(x):
    return ((3*x+1) if x % 2 else x) // 2


def trajectory(x, q):
    states = [x]
    clocks = [0]
    for _ in range(q):
        clocks.append(clocks[-1]+(x & 1))
        x = T(x)
        states.append(x)
    return states, clocks


def inverse_word(bits, root):
    """Read arbitrary binary inverse branches, starting at a compatible root."""
    x = root
    for e in bits:
        if e:
            x, r = divmod(2*x-1, 3)
            assert r == 0 and x & 1
        else:
            x *= 2
    return x


def affine(bits, tail=F(0)):
    """Evaluate F_e1 ... F_ed on the supplied tail, in series order."""
    for e in reversed(bits):
        tail = ((3 if e else 1)*tail+e)/2
    return tail


def ratmod(t, m):
    return t.numerator*pow(t.denominator, -1, m) % m


def solenoid_word_test():
    count = lifts = pairs = 0
    for d in range(1, 14):
        classes = Counter()
        for w in product(range(2), repeat=d):
            k = sum(w)
            classes[k] += 1
            y = affine(w)
            num = y*(1 << d)
            assert num.denominator == 1
            # The diagonal difference in the solenoid is an integer for
            # an arbitrary rational tail with denominator prime to 3.
            for a in (F(1), F(11, 5)):
                assert (1 << d)*affine(w, a) - 3**k*a == num
            count += 1
            # Check the entire inverse word and its low-bit class in both
            # directions, including a lift to a different positive root.
            m = 3**k
            b = ratmod(y, m) + m
            x = inverse_word(w, b)
            assert x == F((1 << d)*b-num, m)
            assert inverse_word(w, b+m) == x+(1 << d)
            xseq, cseq = trajectory(x, d)
            assert xseq[-1] == b and cseq[-1] == k
            assert tuple(z & 1 for z in xseq[:-1]) == tuple(reversed(w))
            lifts += 1
            # Test the affine factorization at every possible cut.
            for l in range(d+1):
                assert y == affine(w[:l]) + F(3**sum(w[:l]), 1 << l)*affine(w[l:])
                pairs += 1
        assert classes == {k: comb(d, k) for k in range(d+1)}
    print("binary words, lifted identity tests, cuts:", count, lifts, pairs)


def make_candidates(q=11, L=4):
    """Use finite sums as candidate points. Include three dilation labels."""
    buckets = defaultdict(list)
    for w in product(range(2), repeat=q):
        y = affine(w)
        for k in range(3):
            t = (3**k)*y
            a = floor(t)
            cell = floor((t-a)*(1 << L)), ratmod(t-a, 3**L)
            buckets[cell].append((k, y, a))
    return buckets


def root_lift_test():
    comparisons = different = 0
    for cell, candidates in make_candidates().items():
        # The common shift need not be determined modulo the full word
        # depth. Only the stated L-k ternary digits are used.
        L = 4
        c = cell[1] + 7*3**L
        for k, y, a in candidates:
            b, rb = divmod(a+c, 3**k)
            assert b > 0 and rb == 0 and ratmod(b-y, 3**(L-k)) == 0
        for l, (k, y, a) in enumerate(candidates):
            b = (a+c) // 3**k
            for j, z, e in candidates[:l]:
                bp = (e+c) // 3**j
                assert abs(3**k*(b-y)-3**j*(bp-z)) < F(1, 2**L)
                comparisons += 1
                different += (k, a) != (j, e)
    assert different > 0   # finite resolution can give genuine ambiguity
    print("pairs in common cells, different (label, integer):", comparisons, different)
    # Two distinct *infinite* words with constant gap 2 after the first gap.
    # Their joint values are diagonal 1 and 2, so their quotient points
    # are both zero. The almost-sure qualifier is essential.
    assert affine((0, 1), F(1)) == 1
    assert affine((1,), F(1)) == 2


def family_test():
    q = 12
    lo, hi = 6, 10
    pairs = hits = passed = order_tests = 0
    boxes = [(s,h) for s in range(4) for h in range(-2,3)]
    edges = [((s,h),(s,h+1)) for s,h in boxes if h < 2]
    edges += [((s,0),(s+1,0)) for s in range(3)]
    for x in range(1 << q, 2 << q):
        table = {}
        for s,h in boxes:
            y = ((x >> s)+h) << s
            a,c = trajectory(y, q)
            b,d = trajectory(y+(1 << q), q)
            assert a[s] == (x >> s)+h and c[s] == 0
            assert c == d and b[-1]-a[-1] == 3**c[-1]
            table[s,h] = (a,c)
        base, k = table[0,0]
        classes = {arm:(a[lo],c[lo]) for arm,(a,c) in table.items()}
        failures = sum(classes[i]!=classes[j] for i,j in edges)
        assert len(set(classes.values())) <= failures+1
        for arm,(a,c) in table.items():
            pairs += 1
            meet = next((t for t in range(lo,hi+1) if k[t]==c[t]), None)
            merged = (k[q],base[q]) == (c[q], a[q])
            if meet is not None:
                hits += 1
                passed += merged
                t = meet
                # From an equal clock onward the only extra parameter is
                # an ordinary integer shift, known from the first t bits.
                s,h = arm
                y = ((x >> s)+h) << s
                aa,cc = trajectory(y+(1 << t), t)
                bb,kk = trajectory(x+(1 << t), t)
                assert cc[-1] == kk[-1] and aa[-1]-bb[-1] == a[t]-base[t]
            # Compare the two date orders on all common odd ranks.
            date = {k[t]:t for t in range(lo,hi+1) if base[t] & 1}
            date2 = {c[t]:t for t in range(lo,hi+1) if a[t] & 1}
            common = sorted(set(date) & set(date2))
            for i,j in zip(common,common[1:]):
                if (date[i]-date2[i])*(date[j]-date2[j]) <= 0:
                    assert meet is not None
                order_tests += 1
    print("truncations, equal clocks in strip, fused among them, order tests:",
          pairs, hits, passed, order_tests)


def preimage_test():
    # Distinct roots can hit the same b with the same odd count.
    # The proof separates their real laws using the root label.
    tested = multiplicities = 0
    for d in range(1, 11):
        trees = defaultdict(dict)
        for b in range(1, 42):
            for w in product(range(2),repeat=d):
                k = sum(w)
                y = affine(w)
                if ratmod(b-y,3**k):
                    continue
                x = inverse_word(w,b)
                assert x not in trees[b]
                trees[b][x] = k
                tested += 1
                assert F(3**k,1<<d)*x == b-y
            counts = Counter(trees[b].values())
            multiplicities += sum(n>1 for n in counts.values())
        direct = defaultdict(dict)
        for x in range(1,(41 << d)+1):
            a,k = trajectory(x,d)
            if a[-1]<=41:
                direct[a[-1]][x] = k[-1]
        assert direct == trees
    assert multiplicities
    print("preimages, (b,d,k) with multiple preimages:", tested, multiplicities)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    solenoid_word_test()
    root_lift_test()
    family_test()
    preimage_test()
