#!/usr/bin/env python3
"""Finite checks for Inverse slopes and Total stopping times.

Author ChatGPT (OpenAI). Thanks to ZzxsA for initiating and supporting
this research. Only the standard library is required. All numerical
inequalities on the displayed constants use exact rational arithmetic.
The path and finite-window tests are checks, not proofs of the limits.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm
from random import Random


def log_bounds(x, K=70):
    """Outward interval for ln(x) by twice the artanh series."""
    x = Q(x)
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x, K)
        return -hi, -lo
    t = (x - 1) / (x + 1)
    assert 0 <= t <= Q(1, 2)
    a = sum((2 * t ** (2 * i + 1) / (2 * i + 1)
             for i in range(K)), Q(0))
    tail = 2 * t ** (2 * K + 1) / ((2 * K + 1) * (1 - t * t))
    # Keep all subsequent rational expressions small.
    scale = 10 ** 38
    return Q(a * scale // 1, scale), Q((a + tail) * scale // 1 + 1, scale)


L2, U2 = log_bounds(2)
L3, U3 = log_bounds(3)


def F(a):
    """At rational a with 4/3 <= a <= 3."""
    la, ua = log_bounds(a)
    lb, ub = log_bounds(a - 1)
    return a * la - (a - 1) * ub - U3, a * ua - (a - 1) * lb - L3


def rate(a, b):
    """Interval for R(v) if 0 < F(a) and a <= v <= b."""
    flo, fhi = F(a)[0], F(b)[1]
    assert 0 < flo <= fhi and a * L2 > U3
    return flo / (b * U2 - L3), fhi / (a * L2 - U3)


def digits(description, lo, hi, prefix):
    assert Q(prefix) < lo <= hi < Q(prefix) + Q(1, 10**len(prefix.split('.')[1]))
    print(description, prefix + '...')


def numbers():
    # F is strictly increasing. Opposite signs enclose its unique zero.
    a = Q('1.6417941207724803694397296')
    b = a + Q(1, 10**25)
    assert F(a)[1] < 0 < F(b)[0]
    digits('a*', a, b, '1.641794120772480369439729')
    digits('theta*', 1 / b, 1 / a, '0.60908976792381867651')
    assert a * L2 > U3
    t, u = 1 / (U2 - L3 / b), 1 / (L2 - U3 / a)
    digits('shortcut', t, u, '41.67764765565440278107')
    digits('unshortened', t * (1 + 1 / b), u * (1 + 1 / a),
           '67.06307639384762850111')
    digits('visitor', (a - 1) * L2 / (U3 - L2), (b - 1) * U2 / (L3 - U2),
           '1.09715429618353444321')
    # c -> a(c) and R(a(c)). Round outward before the logarithms.
    for c_str, prefix in [('40', '0.05643177764'), ('41.6', '0.00261498453')]:
        c = Q(c_str)
        s = 10**25
        lo = Q(c * L3 / (c * U2 - 1) * s // 1, s)
        hi = Q(c * U3 / (c * L2 - 1) * s // 1 + 1, s)
        digits('count exponent at ' + c_str, *rate(lo, hi), prefix)


def ord2(m):
    for i in range(1, m + 1):
        if pow(2, i, m) == 1 % m:
            return i
    raise ValueError(m)


def v3(p):
    assert p > 0
    e = 0
    while p % 3 == 0:
        p //= 3
        e += 1
    return e


def ternary_power(value, depth):
    """An exponent 0 <= t < 2*3**(depth-1) with 2**t = value mod 3**depth."""
    assert value % 3 and depth >= 1
    t = 0 if value % 3 == 1 else 1
    period = 2
    for j in range(2, depth + 1):
        t = next(t + v * period for v in range(3)
                 if pow(2, t + v * period, 3**j) == value % (3**j))
        period *= 3
    return t


def bridge(z, v, h, m, extra=0, bump=0):
    """Construct the odd-modulus part, without materializing 2**s."""
    assert z > 0 and z % 3 and gcd(m, 6) == 1 and h >= 0
    p = ord2(m)
    e = v3(p)
    l = e + m + 2 + extra
    P = 2 * 3**(l + h - 1)
    L = lcm(p, P)
    s = (l - 1) * L + 1 + bump
    ring = 3**(l + h) * m
    target = (pow(2, s, ring) * z - 3**l * v) % ring
    rest = sum(3**i for i in range(1, l))
    t0 = ternary_power(target - rest, e + 1)
    need = (target - rest - pow(2, t0, m)) % m
    sums = {0: ()}
    for i in range(e + 2, e + 2 + m - 1):
        additions = {((v0 + 3**(i - 1)) % m): subset + (i,)
                     for v0, subset in sums.items()}
        sums.update(additions)
    assert len(sums) == m
    t = [0] * (l + 1)
    for i in sums[need]:
        t[i] = 1
        rest += 3**(i - 1)
    r = ternary_power(target - rest, l + h)
    t[1] = next(r + j * P for j in range(L // P)
                if (r + j * P - t0) % p == 0)
    t[0] = s
    for i in range(1, l):
        t[i] = (l - i - 1) * L + (t[i] - 1) % L + 1
    assert t[l] == 0 and all(t[i] > t[i + 1] for i in range(l))
    assert sum(3**(i - 1) * pow(2, t[i], ring) for i in range(1, l + 1)) % ring == target
    # A separate successive-division verification, on shrinking rings.
    y = z % ring
    for i in range(1, l + 1):
        assert y % 3
        g = t[i - 1] - t[i]
        y = (pow(2, g, ring) * y - 1) % ring
        assert y % 3 == 0
        y //= 3
        ring //= 3
    assert ring == 3**h * m and y == v % ring
    return l, s


def parity_prefix(b, u):
    c = r = 0
    z = b
    bits = []
    for j in range(u):
        bits.append(z & 1)
        if z & 1:
            c = 3 * c + 2**j
            r += 1
            z = (3 * z + 1) // 2
        else:
            z //= 2
    assert 2**u * z == 3**r * b + c
    return r, c, bits


def verify_routes():
    rng = Random(367391)
    trials = 0
    for m in range(1, 83):
        if gcd(m, 6) != 1:
            continue
        for _ in range(24):
            z = rng.randrange(1, 10**6)
            z += z % 3 == 0
            h = rng.randrange(7)
            u = rng.randrange(10)
            M = 2**u * 3**h * m
            b = rng.randrange(M)
            r, C, bits = parity_prefix(b, u)
            modulus = 3**(r + h) * m
            v = ((3**r * b + C) * pow(2**u, -1, modulus)) % modulus
            bridge(z, v, r + h, m, extra=rng.randrange(3), bump=rng.randrange(200))
            y = v + 2 * modulus
            x, rem = divmod(2**u * y - C, 3**r)
            assert rem == 0 and x > 0 and x % M == b
            for bit in bits:
                assert x % 2 == bit
                x = (3 * x + 1) // 2 if bit else x // 2
            assert x == y
            trials += 1
    print('mixed-modulus constructions checked', trials)


def windows():
    @lru_cache(None)
    def A(z, i):
        assert z % 3 and 0 <= z < 3**(i + 1)
        if i == 0:
            return 0
        opts = []
        for g in range(1, 4 * i + 1):
            y, rem = divmod((z << g) - 1, 3)
            if rem == 0 and y % 3:
                opts.append(g + A(y % 3**i, i - 1))
        assert opts and min(opts) <= 4 * i
        return min(opts)

    trials = 0
    for n in range(1, 8):
        D = 3**(n + 1)
        states = [z for z in range(D) if z % 3]
        M = max(A(z, n) for z in states)

        def B(z, j):
            return max(M * i - n * A(z % 3**(i + 1), i)
                       for i in range(j + 1))

        for z in states:
            doubling = B((2 * z) % D, n)
            new, rem = divmod(2 * z - 1, 3)
            is_odd_legal = (rem == 0 and new % 3)
            odd = M + B(new, n - 1) if is_odd_legal else -1
            assert max(odd, doubling) >= B(z, n) + n
            if odd > doubling:
                for lift in range(3):
                    assert M + B(new + lift * (D // 3), n) >= B(z, n) + n
            trials += 1
        print('fixed depth', n, 'worst cost', M, 'states', len(states))
    print('window certificates checked on states', trials)


if __name__ == '__main__':
    numbers()
    verify_routes()
    windows()
