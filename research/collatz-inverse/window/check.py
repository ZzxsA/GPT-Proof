"""Exact finite checks for The odd count at the critical Collatz time.

Standard library. All states are continued through the cycle 1,2.
"""
from fractions import Fraction as F
from math import comb


def paths(limit):
    turns = post = 0
    for x in range(1, limit+1):
        states, counts = [x], [0]
        while states[-1] != 1:
            u = states[-1]
            odd = u & 1
            states.append((u*(1+2*odd)+odd)//2)
            counts.append(counts[-1]+odd)
            assert len(states) < 5000
        tau = len(states)-1
        k = 0
        for i in range(1, tau+1):
            if 2**(7*(i-k)) > 3**(8*(counts[i]-counts[k])):
                k = i
        y, n = states[k], counts[k]
        offset = F()
        gap = 0
        for s in range(1, k+1):
            if states[k-s] % 2:
                offset += F(3**gap, 2**s)
                gap += 1
            assert (2**(7*s)) > (3**(8*gap))
        assert gap == n
        assert y-offset == F(x*3**n, 2**k)
        correction = F(y)/(y-offset)
        for _ in range(7):
            i = states[-1]
            states.append(2 if i == 1 else 1)
            counts.append(counts[-1]+(i % 2))
        for t in {k, (k+tau)//2, tau, tau+1, tau+3, tau+6}:
            j = counts[t]
            r = t-k
            drift = F(2**r, 3**(j-n))
            assert F(2**t*y, 3**j)/drift/correction == x
            if t >= tau:
                base = tau+(t-tau) % 2
                d0 = F(2**(base-k), 3**(counts[base]-n))
                assert drift/d0 == F(4, 3)**((t-base)//2)
                assert states[t] == states[base]
                turns += 1
            post += 1
    print('Checked cuts:', limit, 'count slices:', post, 'return multipliers:', turns)


def periodization():
    # Work in units of the period, including exact boundary cases.
    tests = 0
    for m in range(1, 8):
        for i in range(-700, 701):
            s = F(i, 47)
            total = sum(1 for q in range(-25, 26) if 0 <= s-q < m)
            assert total == m
            tests += 1
    print('Rectangular periodizations:', tests)


def binomial():
    cases = 0
    for t in range(1, 15):
        weights = [0]*(t+1)
        for x in range(1, (1 << t)+1):
            y = x
            j = 0
            reverse = []
            for i in range(t):
                odd = y & 1
                if odd:
                    reverse.append(t-i)
                j += odd
                y = ((1+2*odd)*y+odd)//2
            offsets = sum((3**r << (t-s)) for r,s in enumerate(reversed(reverse)))
            assert 2**t*y == 3**j*x+offsets
            weights[j] += 1
            cases += 1
        assert weights == [comb(t,j) for j in range(t+1)]
        full = [0]+weights+[0]
        assert sum(abs(a-b) for a,b in zip(full,full[1:])) == 2*max(weights)
    print('Reversed words with binomial counts:', cases)


if __name__ == '__main__':
    paths(4096)
    periodization()
    binomial()
