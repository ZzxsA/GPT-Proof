"""Exact finite check of the powers-of-3/2 note, using only Python integers."""

from collections import defaultdict
from fractions import Fraction


def hits(xi, size):
    """Count directly, with both endpoints 1/5 and 4/5 included."""
    num, den = xi.numerator, xi.denominator
    count = 0
    for _ in range(size):
        count += den <= 5 * (num % den) <= 4 * den
        num *= 3
        den *= 2
    return count


def minimum_hits(size):
    """Return min H_size over the whole real interval [1, 3/2] and a minimizer."""
    # Scale all interval endpoints to integers. For exponent n, the hit
    # intervals in xi are [(5k+1)u, (5k+4)u], u = 2^n / (5 * 3^n).
    scale = 10 * 3 ** (size - 1)
    left, right = scale, 3 * scale // 2
    events = defaultdict(lambda: [0, 0])  # starts, ends
    events[left] = [0, 0]
    events[right] = [0, 0]
    for n in range(size):
        unit = 2 ** (n + 1) * 3 ** (size - 1 - n)
        for k in range(left // (5 * unit), right // (5 * unit) + 1):
            lo = max(left, (5 * k + 1) * unit)
            hi = min(right, (5 * k + 4) * unit)
            if lo <= hi:
                events[lo][0] += 1
                events[hi][1] += 1

    best, point = size + 1, None
    active, previous = 0, None
    for x, (starts, ends) in sorted(events.items()):
        # On the open gap before x the count is constant.
        if previous is not None and active < best:
            best, point = active, Fraction(previous + x, 2 * scale)
        # At x both starting and ending intervals contribute.
        active += starts
        if active < best:
            best, point = active, Fraction(x, scale)
        active -= ends
        previous = x
    assert active == 0 and 1 <= point <= Fraction(3, 2)
    assert hits(point, size) == best
    return best, point


def main():
    assert hits(Fraction(6, 5), 1) == 1   # fractional part 1/5
    assert hits(Fraction(6, 5), 2) == 2   # next fractional part 4/5
    assert hits(Fraction(1), 2) == 1
    assert hits(Fraction(3, 2), 2) == 2
    print(" N   minimum   a minimizing xi")
    for size in range(2, 29):
        best, point = minimum_hits(size)
        # ceil(log2(size)) gives an upper bound without floating point.
        assert 192 * best >= (size - 1).bit_length() ** 2
        print(f"{size:2d}   {best:7d}   {point}")


if __name__ == "__main__":
    main()
