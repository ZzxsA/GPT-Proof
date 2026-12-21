"""Independent checks for the diameter-two examples.

Check every local first-round labeling for k=4,5 and the two graph
conditions for a wider range.  We don't materialize the enormous
terminal layer.  The universal result uses the argument in the paper.
"""
from itertools import product
from math import comb


def closed_neighborhoods(k):
    if k == 4:
        return [{(i-1) % 5, i, (i+1) % 5} for i in range(5)]
    r = k - 2
    return [{i} | set(range(r, 2*r) if i < r else range(r))
            for i in range(2*r)]


def check(k):
    rows = closed_neighborhoods(k)
    assert len(rows) > k
    for i, row in enumerate(rows):
        assert len(row) == k - 1 and i in row
        for j, other in enumerate(rows):
            assert (j in row) == (i in other)
            # A common closed neighborhood contains both i and j.
            assert row & other
    copies = k * (k - 1) + 1
    ports = copies * len(rows)
    n = 1 + ports + comb(ports, k)
    assert ports + 1 <= n and (copies+k-1)//k == k
    if k <= 5:
        checked = 0
        for colors in product(range(k), repeat=len(rows)):
            # Even an arbitrary second direct transmission cannot fill the row.
            assert any(len({colors[j] for j in row}) + 1 < k for row in rows)
            checked += 1
        print('k =', k, 'local labelings =', checked, 'vertices by formula =', n)
        assert checked == k**len(rows)


if __name__ == '__main__':
    for k in range(4, 81):
        check(k)
    print('Local degree, diameter and counting checks passed for k = 4 through 80.')
