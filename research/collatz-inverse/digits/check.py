"""Finite identities for One digit of a Collatz product. Python 3, no packages.
This program tests conventions and exact finite algebra, not asymptotics.
"""
from itertools import product
from collections import Counter


def step(a):
    return (3*a+1)//2 if a & 1 else a//2


def path(x, m):
    z = [x]
    k = [0]
    for _ in range(m):
        k.append(k[-1] + (z[-1] & 1))
        z.append(step(z[-1]))
    return z, k


def record(z, k):
    # Raising the score to the eighth power allows exact comparison.
    n = min(range(len(z)), key=lambda i: (z[i]**8) << i)
    b, j = z[n], k[n]
    # All future times have score at least 2^((len(z)-1)/8).
    assert (1 << (len(z)-1)) > z[0]**8
    h = n
    v = b
    s = 0
    num = 0
    count = 0
    for i in range(n-1, -1, -1):
        if not (z[i] & 1):
            continue
        g = h-i
        v, rem = divmod((v << g)-1, 3)
        assert rem == 0 and v == z[i] and v**8 > (b**8 << (n-i))
        num = (num << g) + 3**count
        s += g
        h = i
        count += 1
        assert (3**count)*v == (b << s)-num
    assert count == j and h == n-s and (v << h) == z[0]
    return b, n, j, (b << n)-(num << (n-s))


def records_and_bits():
    stats = Counter()
    print(" n   starts    N<=5n    bit=1    product above bit's lower edge")
    for n in range(1, 15):
        r = 159*n // 32
        d = 5*n
        ones = high = post = 0
        for x in range(1 << n, 2 << n):
            z, k = path(x, 8*(n+1))
            b, N, J, prod = record(z, k)
            assert prod == x*3**J
            stats["record identities"] += 1
            for m in (3*n, d, len(k)-1):
                if m < N:
                    continue
                _, tail = path(b, m-N)
                assert J+tail[-1] == k[m]
                assert x*3**k[m] == prod*3**tail[-1]
                stats["frequency identities"] += 1
            value = x*3**k[d]
            bit = (value >> r) & 1
            assert bit == int(2*(value % (1 << (r+1))) >= (1 << (r+1)))
            # Upper and lower halves indexed by all bits through the leading one.
            assert all(((value >> i) & 1) == int(value % (2 << i) >= (1 << i))
                       for i in range(value.bit_length()+2))
            post += (N <= d)
            ones += bit
            high += (value >= 1 << r)
            stats["individual bits"] += value.bit_length()+2
        print(f"{n:2d} {1<<n:8d} {post:8d} {ones:8d} {high:8d}")
    assert path(7, 15)[1][-1] == 7 and 7*3**7 == 15309
    return stats


def signed_sums():
    count = 0
    signs = [s for s in product((-1, 0, 1), repeat=7) if any(s)]
    for b in range(1, 100):
        _, k = path(b, 23)
        v = [(1 << i) * 3**(k[23-i]-k[17]) for i in range(7)]
        for s in signs:
            ind = next(i for i, a in enumerate(s) if a)
            z = sum(a*t for a, t in zip(s, v))
            assert z % (2 << ind) == 1 << ind
            count += 1
    return count


if __name__ == "__main__":
    total = records_and_bits()
    total["signed frequency sums"] = signed_sums()
    for name, count in sorted(total.items()):
        print(name, count)
    print("Finite identities passed. Small-n proportions are not limiting estimates.")
