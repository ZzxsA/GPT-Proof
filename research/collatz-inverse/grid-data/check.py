"""Light checks for comparison.tsv. Python 3.10+ with assertions enabled."""
from fractions import Fraction as F
from pathlib import Path
from csv import reader

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
root = Path(__file__).resolve().parent


def read(path):
    with path.open() as f:
        header, *rows = reader(f, delimiter='\t')
    return header, [tuple(map(int, row)) for row in rows]


def step(n, q):
    return (3*n+q)//2 if n % 2 else n//2


x = 103
cycle = set()
for _ in range(29):
    cycle.add(x)
    x = step(x, 53)
assert x == 103 == min(cycle) and len(cycle) == 29
assert max(cycle) < 65536 and all(n % 53 for n in cycle)
assert sum(n % 2 for n in cycle) == 17
assert sum(n % 4 == 3 for n in cycle) == 8
assert (53*(2**144)//3**72+53)*F(3, 2)**144 < 2**122
assert (2**56+53)*F(3, 2)**12 < 2**64
assert (3**72).bit_length() <= 115


def scalar(t, q):
    count = odd = pair = hit = both = 0
    for x in range(1, q*2**t//3**(t//2)+1):
        if q == 53 and x % 53 == 0:
            continue
        y = x
        for _ in range(t):
            y = step(y, q)
        flag = bool(y % 2 and step(y, q) % 2)
        member = y in ((1, 2) if q == 1 else cycle)
        count += 1
        odd += y % 2
        pair += flag
        hit += member
        both += flag and member
    return count, odd, pair, hit, both


def split_rate(n, p, d, h):
    assert 0 < d <= n and 0 <= h <= min(d, p) and 0 <= p-h <= n-d
    if n > d:
        assert F(p, n) == F(d, n)*F(h, d)+F(n-d, n)*F(p-h, n-d)
    return "-" if n == d else f"{(p-h)/(n-d):.8f}"


header, rows = read(root/'comparison.tsv')
assert header == 't B1 odd1 pair1 in12 grid odd53 pair53 in103 pair_in103'.split()
_, other = read(root.parent/'conditional'/'integers.tsv')
assert len(rows) == len(other) == 12
print(" t     P1         P53    in12/B1   in103/grid   off12      off103     from103")
for i, (row, independent) in enumerate(zip(rows, other), 1):
    t, n, o, p, c, m, u, v, d, h = row
    assert t == 12*i and n == 2**t//3**(t//2)
    assert m+n == 53*2**t//3**(t//2) < 2**36
    assert (m+n)//53 == n
    assert 0 <= p <= o <= n and 0 <= v <= u <= m
    assert (t, n, o, p) == independent[:4] and c == sum(independent[4:6])
    if t <= 48:
        assert (n, o, p, c, 0) == scalar(t, 1)
        assert (m, u, v, d, h) == scalar(t, 53)
    a = split_rate(n, p, c, 0)
    b = split_rate(m, v, d, h)
    print(f"{t:3} {p/n:.8f} {v/m:.8f} {c/n:.8f} {d/m:.8f} {a:>10} {b:>10} {h/m:.8f}")
print("Exact endpoints, cycle and all integer counts checked at 12 dates.")
print("Scalar replay of both grids through t=48. Larger grids require C++ for full regeneration.")
