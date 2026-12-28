"""Exact certificates and light replay for the nine-date note. Use Python 3.10+."""
from csv import reader
from fractions import Fraction as F
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled.")
ROOT = Path(__file__).resolve().parent
J = list(range(0, 25, 3))
weights = [15] + [12]*7 + [13]
assert len(J) == len(weights) and sum(weights) == 112


def phase(j):
    x = F(2**j)
    while x >= 3:
        x /= 3
    return x


def arcs(dates):
    v = sorted((phase(j), j) for j in dates)
    assert v[0][0] == 1 and len(set(dates)) == len(dates)
    ratios = [b/a for (a, _), (b, _) in zip(v, v[1:]+[(F(3), 0)])]
    assert min(ratios) > 1 and prod(ratios) == 3
    return [j for _, j in v], ratios


# Equal-level quantile for the specified rational weights. All comparisons
# with the ninth root use powers, so no floating-point error enters the test.
def quantile(w, lo, hi):
    ids, ratios = arcs(J)
    assert ids == [0, 24, 21, 18, 15, 12, 9, 6, 3]
    assert ratios == [F(2**24, 3**15)] + [F(9, 8)]*8
    jumps = [F(w[J.index(j)], sum(w)) for j in ids]
    z = F(0)
    for r, a in zip(ratios, jumps):
        z = (z+a)/r
    end = z = 3*z/2
    low = []
    for r, a in zip(ratios, jumps):
        z = (z+a)/r
        low.append(z)
    assert z == end and sum(y*(r-1) for y, r in zip(low, ratios)) == 1
    power = F(4, 3)*prod(low)
    assert max(low)**9 < power < min(y*r for y, r in zip(low, ratios))**9
    assert ((F(lo)+sum(low))/9)**9 < power < ((F(hi)+sum(low))/9)**9
    print("Weighted rearrangement bound in", lo, hi)


quantile(weights, ".25006266", ".25006267")
quantile([1]*9, ".24967484", ".24967485")
# Jensen bound at K=8. Compare ((4/3)^(1/8)-1)/(3^(1/8)-1) with 1/4.
r = F("1.1472")
assert r**8 < 3 and (1+(r-1)/4)**8 > F(4, 3)
for dates, lo, hi in [(J, ".25006278", ".25006279"),
                      (range(9), ".24934141", ".24934142"),
                      (range(10), ".25039980", ".25039981")]:
    _, ratios = arcs(dates)
    test = lambda v: prod(1+F(v)*(z-1) for z in ratios)
    assert test(lo) < F(4, 3) < test(hi)
    print("Optimal bound for", list(dates), "in", lo, hi)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


for n in range(1, 257):
    x = n
    for _ in range(256):
        x = step(x)
    assert x in (1, 2)
assert (3*256+1)**63 < 2**100*256**63
assert 2*F(63, 100)-1 == F(13, 50)
assert (F(3, 2)**25) < 2**15
assert (2**30+1)*F(3, 2)**144 < 2**115
assert (2**144 // 3**24) < 2**128
print("Small starts, other-cycle bound and integer-block size estimates passed.")


def direct(t, n):
    counts = [0]*20
    for x in range(1, n+1):
        y = x
        for _ in range(t):
            y = step(y)
        counts[0] += y % 2
        counts[1] += (y % 2 and step(y) % 2)
        counts[2] += (y == 1)
        counts[3] += (y == 2)
        for i in range(8):
            y = step(step(step(y)))
            counts[4+2*i] += (y > 2)
            counts[5+2*i] += (y % 2 and step(y) % 2)
    return counts


def check_table():
    with (ROOT/'integers.tsv').open() as f:
        header, *rows = reader(f, delimiter='\t')
    names = ['t', 'B1', 'odd1', 'pair1', 'ones', 'twos']
    for j in J[1:]:
        names += [f'out_{j}', f'pair_{j}']
    assert header == names and len(rows) == 12
    print("t   starts       raw_pair   outside    conditional   weighted")
    for i, row in enumerate(rows, 1):
        t, n, odd, pair, one, two, *v = map(int, row)
        assert t == 12*i and n == 2**t // 3**(t//2)
        assert n < 2**30 and len(v) == 16
        assert 0 <= pair <= odd-one <= n-one-two <= n
        out = [n-one-two]+v[::2]
        pairs = [pair]+v[1::2]
        assert out == sorted(out, reverse=True)
        assert all(0 <= p <= u for p, u in zip(pairs, out))
        if t <= 72:
            assert direct(t, n) == list(map(int, row[2:]))
        if min(out):
            w = sum(a*F(p, u) for a, p, u in zip(weights, pairs, out))/112
            print(f"{t:3} {n:10}   {pair/n:.8f} {out[0]/n:.8f}   {pair/out[0]:.8f}   {float(w):.8f}")
        else:
            print(f"{t:3} {n:10}   conditional probability undefined")
    assert F(".09180874") < F(pair, n) < F(".09180875")
    assert F(".24284793") < F(pair, out[0]) < F(".24284794")
    assert F(".240025115") < w < F(".240025125")
    assert (n, out[0], pair, out[-1]) == (989894783, 374230046, 90880994, 204198313)
    print("All 12 rows checked. Direct scalar enumeration through t=72.")


if __name__ == "__main__":
    check_table()
