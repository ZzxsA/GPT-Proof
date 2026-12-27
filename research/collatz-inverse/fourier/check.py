"""Finite exact checks for Fourier decay at individual Collatz roots.

Only standard Python is required. The checks use integers or rational
arithmetic and do not estimate constants in the limit theorems.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

checks = Counter()


def nu2(n):
    assert n
    return (n & -n).bit_length() - 1


def advance(x, q):
    k = 0
    for _ in range(q):
        if x % 2:
            x, k = (3*x+1)//2, k+1
        else:
            x //= 2
    return x, k


def parity():
    for q in range(1, 14):
        residues = set()
        for x in range(2**q):
            z, mask = x, 0
            for i in range(q):
                mask += (z % 2) << i
                z, _ = advance(z, 1)
            residues.add(mask)
            for h in (1, -2, 6, 18, 2**q+1):
                agree = advance(x, q) == advance(x+h, q)
                translated = advance(x+2**q, q) == advance(x+2**q+h, q)
                assert agree == translated
                checks["low-bit pair tests"] += 1
        assert len(residues) == 2**q
        checks["parity bijection levels"] += 1


def encode(gaps):
    """Return the total d and the exact integer U=2**d Y."""
    d, U, power = 0, 0, 1
    for gap in gaps:
        d, U = d+gap, (U << gap)+power
        power *= 3
    return d, U


def inverse(b, max_length):
    """Generate all compatible (unguarded) words recursively at b."""
    def walk(x, d, states, gaps):
        for g in range(1, max_length-d+1):
            y, rem = divmod((x << g)-1, 3)
            if rem:
                continue
            assert y > 0 and y % 2
            more = gaps+(g,)
            extended = states+((d+g, y),)
            yield more, extended
            yield from walk(y, d+g, extended, more)
    yield from walk(b, 0, ((0, b),), ())


def forward(x, d):
    states = [x]
    parities = []
    for i in range(d):
        if states[-1] % 2:
            parities.append(i)
        states.append(advance(states[-1], 1)[0])
    gaps = tuple(reversed([b-a for a, b in zip(parities, parities[1:]+[d])]))
    return states, gaps


def paths():
    bound, length = 29, 14
    seen = {}
    for b in range(1, bound+1):
        for gaps, pairs in inverse(b, 18):
            d, x = pairs[-1]
            n = len(gaps)
            total, U = encode(gaps)
            assert total == d and (b << d)-U == x*3**n
            fwd, reverse = forward(x, d)
            assert fwd[-1] == b and reverse == gaps
            if d <= length:
                assert (b, d, x) not in seen
                seen[b, d, x] = gaps
            record = min(range(d+1), key=lambda i: (fwd[i]**8 << i, i))
            legal = []
            for k, (s, y) in enumerate(pairs):
                weak = all(z**8 << (s-v) >= y**8 for v, z in pairs[:k])
                strict = all(z**8 > y**8 << (v-s) for v, z in pairs[k+1:])
                if weak and strict:
                    legal.append(k)
            assert len(legal) == 1
            k = legal[0]
            s, y = pairs[k]
            assert (d-record, fwd[record]) == (s, y)
            s1, U1 = encode(gaps[:k])
            s2, U2 = encode(gaps[k:])
            assert s1+s2 == d and U == (U1 << s2) + 3**k * U2
            checks["inverse words and earliest minima"] += 1
            if k != 0:
                continue
            assert all(z**8 > b**8 << (d-i) for i, z in enumerate(fwd[:-1]))
            checks["strict words"] += 1
            for level in (1, 2, 4, 8):
                accepted = [int(1 << t >= (3**i << level))
                            for i, (t, _) in enumerate(pairs)]
                chi = [b0-a0 for a0, b0 in zip(accepted, accepted[1:])]
                assert sum(chi) == accepted[-1]
                checks["signed telescopes"] += 1
                checks["downward crossings"] += chi.count(-1)
            for h in (1, 2, -2, 6, -6, 18):
                if x+h <= 0:
                    continue
                for q in range(1, min(d, 11)):
                    if (x+h)**8 <= (b**8 << (d+8*q)):
                        break
                    t, clock = advance(x, q)
                    if (t, clock) != advance(x+h, q):
                        continue
                    u = nu2(x+h)
                    assert u < q
                    other, other_gaps = forward((x+h) >> u, d-u)
                    assert len(other_gaps) == n and other[-1] == b
                    assert all(z**8 > b**8 << (d-u-i)
                               for i, z in enumerate(other[:-1]))
                    assert other_gaps[:n-clock] == gaps[:n-clock]
                    _, Unew = encode(other_gaps)
                    assert Unew << u == U - 3**n * h
                    checks["covering shifts" if h == 1 else "translation shifts"] += 1
                    if h % 3 == 0:
                        checks["translations preserving trits"] += 1
                    break
    for x in range(1, (bound << length)//3+1, 2):
        z, odd = x, []
        for d in range(1, length+1):
            if z % 2:
                odd.append(d-1)
            z = advance(z, 1)[0]
            if z <= bound:
                gaps = tuple(reversed([b-a for a, b in zip(odd, odd[1:]+[d])]))
                assert seen.pop((z, d, x)) == gaps
                checks["independent forward scan hits"] += 1
    assert not seen


def digits():
    for r in range(1, 7):
        for d in range(r, 15):
            numerators = set()
            for cuts in combinations(range(1, d), r-1):
                gaps = tuple(b-a for a,b in zip((0,)+cuts,cuts+(d,)))
                _, U = encode(gaps)
                assert U not in numerators
                numerators.add(U)
                t, V = encode(gaps[:-1])
                assert (U-(V << (d-t))) % (3**(r-1)) == 0
                checks["fixed-total integer encodings"] += 1
            for h in (1, 2):
                level = 3**(r+h)
                inv = pow(2, -d, level)
                actual, formal = Counter(), Counter()
                for U in numerators:
                    low = (U*inv) % (3**r)
                    for j in range(3**h):
                        z = low+3**r*j
                        x, rem = divmod((z << d)-U, 3**r)
                        assert not rem
                        actual[z, x % (3**h)] += 1
                    for x in range(3**h):
                        z = (inv*(U+3**r*x)) % level
                        formal[z, x] += 1
                assert actual == formal
                checks["terminal trit counts"] += actual.total()


def traces():
    level = [Fraction(1)]
    for n in range(1, 6):
        small, modulus = 3**(n-1), 3**n
        period = 2*small
        new = []
        for z in range(modulus):
            acc = Fraction(0)
            for g in range(1, period+1):
                x, rem = divmod((z << g)-1, 3)
                if not rem:
                    acc += level[x % small] * (1 << (period-g))
            new.append(3*acc / ((1 << period)-1))
        for z in range(modulus):
            x, rem = divmod(2*z-1, 3)
            extra = 3*level[x % small] if not rem else 0
            assert 2*new[z] == new[(2*z) % modulus]+extra
            checks["ternary trace recurrence values"] += 1
        assert sum(new) == modulus
        level = new


def carries():
    rng = Random(20261227)
    for case in range(240):
        N = (64, 128, 256, 512, 1024)[case % 5]
        if case % 2:
            xi = rng.randrange(1, 3**N, 3)
            run = 0
        else:
            run = N//8
            xi = (1 if case % 4 else -5) << (4*run)
        sums = [4]*run
        sums.extend(2+nu2(rng.getrandbits(80))+nu2(rng.getrandbits(80))
                    for _ in range(N//2-run))
        B, reps, digits0 = [0], [], []
        for j in range(N//2+1):
            modulus = 3**(N-2*j)
            centered = (xi*pow(2, -B[-1], modulus)
                        + modulus//2) % modulus-modulus//2
            reps.append(centered)
            if j < N//2:
                B.append(B[-1]+sums[j])
            if j:
                pair = sums[j-1]
                carry, rem = divmod((centered << pair)-reps[j-1], modulus)
                assert not rem and abs(carry) <= (1 << (pair+2))
                digits0.append(carry)
                checks["paired carry identities"] += 1
        if not run:
            continue
        assert all(x == 0 for x in digits0[:run]) and digits0[run] != 0
        T, v = run+1, nu2(reps[0])
        assert B[T-1] <= v < B[T]
        h, U = B[T]-v, reps[0] >> v
        k, rem = divmod(digits0[T-1], 1 << (v-B[T-1]))
        assert not rem and abs(k) <= 1 << (h+2)
        for P in range(min(32, N//2-T)):
            q = B[T+P]-v
            assert reps[T+P] << q == U+3**(N-2*T-2*P)*k
            assert (9**T*U+3**(N-2*P)*k) % (1 << q) == 0
            k = 9*k+(digits0[T+P] << q)
            checks["post-run observations"] += 1
    for j in range(1, 2049):
        assert nu2(9**j-1) == 3+nu2(j)
        checks["order-of-nine valuations"] += 1


def affine_code():
    """Sections 9 and 10, including formal Abel pairs for every odd m."""
    for n in range(1, 15):
        m = 1 << n
        codes, residues = set(), set()
        for mask in range(m):
            positions = [i+1 for i in range(n) if (mask >> i) & 1]
            k = len(positions)
            U = sum(3**j << (n-i) for j, i in enumerate(positions))
            assert (k, U % m) not in codes
            codes.add((k, U % m))
            x = (-U * pow(3, -k, m)) % m
            assert x not in residues
            residues.add(x)
            b = x
            for i in range(n):
                assert b % 2 == (mask >> (n-1-i)) & 1
                b = advance(b, 1)[0]
            assert (b << n) == U + 3**k * x
            checks["bit codes at fixed odd count"] += 1
            if x % 2 == 0:
                continue
            gaps = tuple(v-u for u, v in zip([0]+positions, positions))
            assert encode(gaps) == (n, U)
            z = (U * pow(2, -n, 3**k)) % (3**k)
            assert b % (3**k) == z
            tail = Fraction(12345, 128)
            R = (U + 3**k * tail)/m
            assert (R-z)/3**k - (tail-x)/m == (b-z)//(3**k)
            checks["circle projection identities"] += 1
            if n >= 2 and x < m//2:
                y = x + m//2
                a, h = advance(x, n-1)
                c, j = advance(y, n-1)
                assert h == j and c - a == 3**h
                # The phase of y is the negative of the phase of x.
                # Check the resulting polynomial after factoring the latter.
                ell = advance(y, n)[1]
                for t in (-3, -1, 1, 2):
                    assert t**k - t**ell == (1-t)*(-1)**a*t**h
                checks["Abel pairing identities"] += 1
            q = k//2
            if q > 0 and advance(x, q) == advance(x+1, q):
                s = nu2(x+1)
                y = (x+1) >> s
                assert 1 <= s < q and advance(y, n-s)[1] == k
                assert 0 < y < 1 << (n-s)
                assert -(y << s) <= -x and ((1-y) << s) >= 1-x
                checks["circle interval coverings"] += 1
        assert len(codes) == len(residues) == m


def real_carries():
    """Long runs with nonintegral, either-sign initial real frequencies."""
    rng = Random(32775)
    for run in range(3, 43):
        for sign in (-1, 1):
            t = (sign * 5 << (4*run)) + Fraction(1, 7)
            sums = [4]*run + [rng.randint(2, 9) for _ in range(36)]
            A, B, digits0 = [], [0], []
            for j in range(len(sums)+1):
                if j:
                    B.append(B[-1]+sums[j-1])
                real = t*9**j/(1 << B[-1])
                A.append((real+Fraction(1, 2)) // 1)
                assert Fraction(-1, 2) <= real-A[-1] < Fraction(1, 2)
                if j:
                    b = sums[j-1]
                    carry = 9*A[-2] - (A[-1] << b)
                    assert abs(carry) <= (1 << (b+2))
                    digits0.append(carry)
            assert all(x == 0 for x in digits0[:run]) and digits0[run] != 0
            v, T = nu2(A[0]), run+1
            assert B[T-1] <= v < B[T]
            U = A[0] >> v
            k, rem = divmod(digits0[T-1], 1 << (v-B[T-1]))
            assert rem == 0
            for P in range(32):
                q = B[T+P]-v
                assert A[T+P] << q == 9**(T+P)*U-k
                assert (9**T*U - pow(9, -P, 1 << q)*k) % (1 << q) == 0
                k = 9*k+(digits0[T+P] << q)
                checks["real post-run observations"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run Python without -O so assertions are enabled.")
    for routine in (parity, paths, digits, traces, carries, affine_code, real_carries):
        routine()
    print("All finite checks passed.")
    for name, count in sorted(checks.items()):
        print(f"{name:38s} {count:8d}")
