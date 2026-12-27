#!/usr/bin/env python3
"""Finite checks for the cache and Fourier reductions. Python 3.10+, no packages.

Run with "python3 checks.py". The complex comparisons check signs and layouts.
The discrete checks use integers and rational numbers, except for the weights
in the session bound. These checks do not establish the asymptotic estimates
or test the external theorems on networks and Fourier circuits.
"""

from cmath import exp
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import log2, sqrt, tau


def require(condition, context):
    if not condition:
        raise AssertionError(context)


@lru_cache(maxsize=None)
def roots(n):
    return [exp(-1j * tau * d / n) for d in range(n)]


def dft(x, inverse=False):
    """Direct summation in natural order. Only the inverse is normalized."""
    n = len(x)
    w = roots(n)
    sign = -1 if inverse else 1
    return [sum(v * w[sign * d * i % n] for i, v in enumerate(x))
            / (n if inverse else 1) for d in range(n)]


def comparison(x, y, context):
    scale = max(1, max(map(abs, y)))
    error = max(abs(a - b) for a, b in zip(x, y, strict=True)) / scale
    require(error < 1e-10, (context, error))
    return error


def block_via_long(x, n, width):
    """Sparse circular convolution on n * width entries."""
    phi = [roots(2 * n)[t * (t + n % 2) % (2 * n)] for t in range(n)]
    kernel = [0] * len(x)
    kernel[::width] = [1 / z for z in phi]
    scaled = [z * phi[-(i // width)] for i, z in enumerate(x)]
    spectrum = [u * v for u, v in zip(dft(kernel), dft(scaled), strict=True)]
    return [z * phi[i // width] for i, z in enumerate(dft(spectrum, inverse=True))]


def walsh(x):
    return [sum((-1) ** (i & j).bit_count() * z for i, z in enumerate(x))
            for j in range(len(x))]


def square_transpose(rows, binary):
    """Two row permutations around a spectral shift, then column negation."""
    n = len(rows)

    def permute(row, i):
        return [row[i ^ v if binary else (i + v) % n] for v in range(n)]

    tmp = [permute(row, i) for i, row in enumerate(rows)]
    for v in range(n):
        column = [row[v] for row in tmp]
        if binary:
            freq = [z * (-1) ** (d & v).bit_count() for d, z in enumerate(walsh(column))]
            raw = walsh(freq)
            require(all(z % n == 0 for z in raw), ("Walsh division", n, v))
            shifted = [z // n for z in raw]
        else:
            freq = [z * roots(n)[d * v % n] for d, z in enumerate(dft(column))]
            shifted = dft(freq, inverse=True)
        for row, z in zip(tmp, shifted, strict=True):
            row[v] = z
    out = [permute(row, i) for i, row in enumerate(tmp)]
    return out if binary else [[row[-j] for j in range(n)] for row in out]


def layout(rows):
    """Test both rectangular layouts with distinct integer labels."""
    n, width = len(rows), len(rows[0])
    if width < n:
        pieces = []
        for start in range(0, n, width):
            chunk = rows[start:start + width]
            padded = chunk + [[0] * width] * (width - len(chunk))
            pieces.append((len(chunk), layout(padded)))
        return [p[j * width + i] for j in range(width)
                for count, p in pieces for i in range(count)]

    m = 1 << (n - 1).bit_length()
    lanes = (width + n - 1) // n
    require(m * lanes < 4 * width, ("strip count", n, width))
    squares = []
    for a in range(lanes):
        data = [[rows[i][j * lanes + a] if i < n and j * lanes + a < width else 0
                 for j in range(m)] for i in range(m)]
        squares.append(square_transpose(data, binary=True))
    return [squares[j % lanes][j // lanes][i] for j in range(width) for i in range(n)]


def check_fourier():
    worst = 0
    for n in range(2, 17):
        # In units of -pi/n, this tests phases exactly modulo 2n.
        def phase(t):
            return t * (t + n % 2) % (2 * n)

        for u, a in product(range(n), repeat=2):
            require(phase(u - a) == phase(u - a + n), ("period", n, u, a))
            require((phase(u) + phase(-a) - phase(u - a) - 2 * u * a) % (2 * n) == 0,
                    ("chirp phase", n, u, a))

        rows = [[i * n + j + 1 for j in range(n)] for i in range(n)]
        transposed = square_transpose(rows, binary=False)
        for j in range(n):
            worst = max(worst, comparison(transposed[j], [row[j] for row in rows],
                                          ("cyclic transpose", n, j)))
        for width in range(1, 17):
            size = n * width
            labels = [list(range(i, i + width)) for i in range(0, size, width)]
            order = layout(labels)
            require(order == [i * width + j for j in range(width) for i in range(n)],
                    ("binary transpose", n, width))
            x = [complex((11 * i + 3) % 47 - 23, (i * i + 5) % 31 - 15) for i in range(size)]
            block = block_via_long(x, n, width)
            for b in range(width):
                worst = max(worst, comparison(block[b::width], dft(x[b::width]),
                                              ("block DFT", n, width, b)))
            # The order computed by the padded Walsh procedure supplies the
            # gather indices for the final transpose of the complex data.
            packed = []
            for d in range(n):
                packed.extend(dft([block[d * width + b] * roots(size)[b * d % size]
                                   for b in range(width)]))
            worst = max(worst, comparison([packed[i] for i in order], dft(x),
                                          ("natural order", n, width)))
    print(f"Fourier and layout checks passed for 2 <= n <= 16, 1 <= B <= 16 "
          f"(max scaled error {worst:.2e}).")


def check_shear():
    def p(t, x, y):
        # J diag(1+t, 1-t) J / 2 on a column.
        a, b = (1 + t) * (x + y), (1 - t) * (x - y)
        return a / 2 + b / 2, a / 2 - b / 2

    for i, j in [(1, 0), (0, 1)]:
        x, y = p(3, Fraction(i), Fraction(-5 * j, 9))
        x, y = p(2, x, Fraction(-3, 2) * y)
        require((-x / 8, -2 * y / 5) == (i, i + j), "binary shear")
    print("The two columns of the binary shear agree exactly.")


def add(x, y, sign=1):
    return [s + sign * t for s, t in zip(x, y, strict=True)]


def triangular(h, x):
    return [sum(h[j] * x[i - j] for j in range(i + 1)) for i in range(len(x))]


def occupied_add(h, x, y, z, w):
    """Add T(h)x to y via padding P, circulant C and restriction R.

    Use two nested four-update compositions to add RCPx. The registers z
    and w start with data and must be restored exactly.
    """
    a, m = len(h), len(z)
    before = (z, w)
    padded = x + [0] * (m - a)
    for sign in (1, -1):
        z = add(z, padded, sign)
        cz = [sum(c * z[(i - j) % m] for j, c in enumerate(h)) for i in range(m)]
        w = add(w, cz)
        y = add(y, w[:a], sign)
        w = add(w, cz, -1)
        y = add(y, w[:a], -sign)
    require((z, w) == before, ("workspace", a, m))
    return y


def check_occupied():
    # Use u=2 in Q. The commutator identity needs only u^j != 1 for
    # 1 <= j < a, so this specialization keeps the test exact.
    for a in range(2, 13):
        h = [(-1) ** i * (i + 1) for i in range(a)]
        f, g = [Fraction(1)], [Fraction(1)]
        for i in range(1, a):
            f.append(sum(h[j] * f[i - j] for j in range(1, i + 1)) / (2 ** i - 1))
            g.append(-sum(f[j] * g[i - j] for j in range(1, i + 1)))
        z = [3 * i + 1 for i in range(2 * a)]
        w = [2 * i - 5 for i in range(2 * a)]

        def pair(s, inv, x, y):
            # A signed swap and three shears realize S direct sum S^{-1}.
            x, y = [-v for v in y], x
            x = occupied_add(s, y, x, z, w)
            y = occupied_add([-v for v in inv], x, y, z, w)
            return occupied_add(s, y, x, z, w), y

        for index in range(2 * a):
            e = [int(i == index) for i in range(2 * a)]
            x, y = pair(g, f, e[:a], e[a:])
            x = [v / (2 ** i) for i, v in enumerate(x)]
            x, y = pair(f, g, x, y)
            x = [v * (2 ** i) for i, v in enumerate(x)]
            require((x, y) == (triangular(h, e[:a]), e[a:]), ("commutator", a, index))
    print("Occupied-register composition and recovery passed exactly for 2 <= a <= 12.")


def check_sessions():
    # Enumerate arbitrary integer profiles. Some need not arise from a DFT.
    count = 0
    for n in range(2, 7):
        weight = [sqrt(log2(min(n, i + 2))) for i in range(8)]
        for q in range(1, 8):
            for prefix in product(range(n + 1), repeat=q - 1):
                profile = prefix + (0,)
                start, cost, boundary = 0, 0, 0
                for t, m in enumerate(profile, 1):
                    k = t - start
                    cost += weight[m]
                    if m <= k:
                        require(k * weight[k] <= 3 * sqrt(2) * cost, (n, profile, start, t))
                        boundary += m
                        start, cost = t, 0
                require(start == q and boundary <= q, ("cuts", n, profile))
                count += 1
    print(f"Greedy session checks passed on {count} profiles (2 <= n <= 6, 1 <= Q <= 7).")


if __name__ == "__main__":
    check_fourier()
    check_shear()
    check_occupied()
    check_sessions()
