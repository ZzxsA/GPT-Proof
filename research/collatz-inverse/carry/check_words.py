"""Small exact sanity checks of parity coding, the split and the records.

These tests do not establish any asymptotic assertions.
"""
from fractions import Fraction as F
from itertools import product

assert __debug__


def path(x, n):
    states, counts = [x], [0]
    for _ in range(n):
        a = x % 2
        x = (x if a == 0 else 3*x+1)//2
        states.append(x)
        counts.append(counts[-1]+a)
    return states, counts


def sign_test():
    # Use the parity word as a triangular image of the sum with a constant.
    # Also exhaust the constant and both inputs below the previous digit.
    n = 7
    values = [path(x, n)[0] for x in range(2**n)]
    assert len({tuple(a % 2 for a in w[:-1]) for w in values}) == 2**n
    checks = 0
    for i in range(1, n):
        half = 1 << (i-1)
        for a, b, c in product(range(half), range(half), range(4*half)):
            sig = 1
            for x, y in product(range(2), repeat=2):
                total = (a+b+c+(x+y)*half) % (4*half)
                val = 2*(values[total][i] % 2)-1
                for p, q in product(range(2), repeat=2):
                    z = (total+(p+q)*2*half) % (4*half)
                    assert 2*(values[z][i] % 2)-1 == val*(-1)**(p+q)
                sig *= val
            assert sig == -1
            checks += 1
    print("Sign products checked:", checks)


def numerator(bits):
    R = 0
    for j, a in enumerate(bits):
        if a:
            R = 3*R+2**j
    return R


def split_one(start, m, slope, intercept):
    n = 2*m
    S = (307*m+99)//100
    states, J = path(start, S)
    a, d = slope.numerator, slope.denominator
    if any(2**((d-a)*i) > 3**(d*J[i])*2**(intercept*d)
           for i in range(S+1)):
        return 0
    # E_j is ordered by 3^(d J_j)/2^((d-a)j).
    E = [F(3**(d*J[j]), 2**((d-a)*j)) for j in range(n+1)]
    for i in range(n+1):
        j = min(range(i, n+1), key=E.__getitem__)
        if 3**(d*J[i])*E[j] >= 2**(d*(n-i))*E[n]:
            break
    assert i > 0
    r = (a*i+d-1)//d
    L = (3**J[i]-1).bit_length()
    bits = [v % 2 for v in states[:n]]
    P, U, V = bits[:r], bits[r:i], bits[i:]
    mod, mod2 = 3**J[i], 3**J[n]
    R, R2, R3 = (numerator(w) for w in (P, U, V))
    assert R2 <= n*mod*2**intercept
    assert R3 <= n*2**L
    A = (pow(2, -n, mod)*3**sum(U)*R+pow(2, r-n, mod)*R2) % mod
    B = (pow(2, i-n, mod2)*R3) % mod2
    e, rem = divmod(states[n]-3**sum(V)*A-B, mod2)
    assert rem == 0
    left, right = (3**sum(V)*A) % 2**L, B % 2**L
    assert (pow(3, -sum(V), 2**L)*left) % 2**L == A
    assert (left+right+e*mod2-states[n]) % 2**L == 0
    if L+n <= S:
        assert 3**(d*J[n+L])*2**(intercept*d) >= 2**((n+L)*(d-a))
    return 1


def split_test():
    counts = []
    for slope, intercept in [(F(0), 0), (F(0), 2), (F(1, 8), 0), (F(1, 5), 0)]:
        total = 0
        for m in (3, 4, 5, 6):
            for first in (1, 2**97+3**53):
                total += sum(split_one(x, m, slope, intercept)
                             for x in range(first, first+4**m))
        assert total > 0
        counts.append(total)
    print("Admissible words in the split tests:", *counts)


def record_test():
    n, edges, repeats = 60, 0, 0
    for x in list(range(1, 3100))+[2**200+17*j for j in range(300)]:
        states, J = path(x, n)
        records = []
        for a, d in [(1, 5), (1, 6), (1, 8), (1, 10)]:
            values = [F(2**((d-a)*i), 3**(d*J[i])) for i in range(n+1)]
            k = max(range(n+1), key=values.__getitem__)
            records.append(k)
            # D_k >= a*k/d. The shift is <= (1/3)*sum_j 2^(-j/10) <= 20/3.
            assert 2**((d-a)*k) >= 3**(d*J[k])
            assert 0 <= states[k]-F(3**J[k]*x, 2**k) <= F(20, 3)
        for i, (p, q) in enumerate(zip(records, records[1:])):
            assert p <= q
            b, c = [5, 6, 8, 10][i:i+2]
            dt = q-p
            ratio = F(2**dt, 3**(J[q]-J[p]))
            assert ratio**c >= 2**dt >= ratio**b
            assert 0 <= states[q]-states[p]/ratio <= F(20, 3)
            if dt == 0:
                repeats += 1
            else:
                edges += 1
    assert edges and repeats
    print("Record segments, positive and zero durations:", edges, repeats)


if __name__ == "__main__":
    sign_test()
    split_test()
    record_test()
