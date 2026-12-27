"""Exact checks for peak-glide.tex. Standard library Python 3.
ChatGPT (OpenAI), with thanks to ZzxsA for initiating and supporting the project.
"""
from math import gcd
from itertools import product


def psi(z, g):
    y, rem = divmod((z << g) - 1, 3)
    assert rem == 0 and y % 3
    return y


def trit(g):
    return pow(2, -g, 3)


def correction(z, g, t):
    good = [h for h in (g, g+2, g+4) if (z << h) % 9 == 1+3*t]
    assert len(good) == 1
    return good[0]


def library(r, a, L):
    z = r
    suffix = []
    assert r % 3 and gcd(L, 6) == 1
    for _ in range(a):
        g = next(i for i in range(2, 8) if (z << i) % 9 in (4, 7))
        z = psi(z, g)
        suffix.append(g)
    step = 1
    if L > 1:
        while (9**step - 8**step) % L:
            step += 1
    N = (L-2)*step+1 if L > 1 else 0
    lead = 2
    while True:
        trail = 1
        while True:
            m = lead + 2*N + trail + a
            s = lead + 3*N + 2*trail + sum(suffix)
            if 3**m <= 2**s or 10*3**m < 11*2**s:
                break
            trail += 1
        if 3**m > 2**s:
            break
        lead += 1
    words = {}
    for j in range(L):
        f = [1]*lead
        for i in range(N):
            f.extend([2, 1] if i % step == 0 and i < j*step else [1, 2])
        f.extend([2]*trail + suffix[::-1])
        assert len(f) == m and sum(f) == s
        assert all(3**i * 2**s > 3**m * 2**sum(f[:i]) for i in range(1, m))
        z = r
        for g in f:
            z = (3*z+1)*pow(2, -g, L) % L
        assert z not in words
        words[z] = tuple(reversed(f))
    assert sorted(words) == list(range(L))
    return words


def follow(z, inv):
    for g in inv:
        z = psi(z, g)
    return z


def lift(z, modulus3, t, L):
    u = (t-z)*pow(modulus3, -1, L) % L
    x = z+modulus3*u
    if x % 2 == 0:
        x += modulus3*L
    return x+2*modulus3*L


def repair(r, a, L, words, residue, fail):
    # Construct trits one by one to force the prescribed fresh mismatches.
    m = len(words[0])
    nominal, actual = [], []
    z = r % 3
    power = 3
    for j, f in enumerate(fail):
        pre = j*m
        source = lift(z, power, residue, L)
        w = words[follow(source, actual) % L]
        repaired = False
        for i in range(m):
            g = w[i]
            t = trit(w[i+1]) if i+1 < m else r % 3
            chosen = g + (2 if f == i else 0)
            opts = []
            for k in range(3):
                z0 = z+k*power
                x = lift(z0, 3*power, residue, L)
                y = follow(x, actual)
                if correction(y, g, t) == chosen:
                    opts.append((z0, x))
            assert len(opts) == 1
            z, x = opts[0]
            power *= 3
            if j and i < a and chosen != g and not repaired:
                repaired = True
                actual[pre-1] += 6
                actual = actual[:pre]
                y = follow(x, actual)
                w = words[y % L]
                for h in range(i+1):
                    new = correction(y, w[h], trit(w[h+1]))
                    actual.append(new)
                    y = psi(y, new)
            else:
                actual.append(chosen)
        nominal.extend(w)
    y = lift(z, power, residue, L)
    good = 0
    for j in range(len(fail)):
        block = actual[j*m:(j+1)*m]
        ref = nominal[j*m:(j+1)*m]
        assert all(d >= e and not (d-e)%2 for d,e in zip(block,ref))
        y = follow(y, block)
        if j+1 < len(fail) and block == ref:
            good += 1
            assert y % (3**a*L) == r % (3**a*L)
    return good


def main():
    good = cases = 0
    for r, a, L in [(1,1,1), (8,2,5), (7,3,7)]:
        words = library(r, a, L)
        for t in sorted({0, L-1}):
            for f in product(range(-1, a+1), repeat=2):
                good += repair(r, a, L, words, t, (-1,)+f+(-1,))
                cases += 1
        print("residue", r, "mod", 3**a*L, "length", len(words[0]))
    assert good
    print("Exact schedules", cases, "verified clean boundaries", good)


if __name__ == "__main__":
    main()

