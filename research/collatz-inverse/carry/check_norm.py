"""Carry estimate. Verify the one-variable norm bounds and the full parameter box.

Uses integer and rational arithmetic. Run as python3 check_norm.py.
"""
from fractions import Fraction as F
from math import comb, isqrt
from functools import cache

RHO = F("0.186159")
RATIOS = F("0.79771"), F("0.98304")
MAX_R = F("0.149"), F("0.184")
POLYS = [
    [F(a, 1000) for a in (1000, 341, 169, 99, 65)],
    [F(a, 1000) for a in (1000, 324, 158, 92, 60)],
]
B = F(62, 100)
assert __debug__


# Polynomials in the parameter r in ascending order.
def add(*args):
    out = [0] * max(len(a) for a in args)
    for a in args:
        for j, x in enumerate(a):
            out[j] += x
    return out


def scale(a, x):
    return [v * x for v in a]


def prod(*args):
    out = [1]
    for a in args:
        b = [0] * (len(a) + len(out) - 1)
        for i, x in enumerate(out):
            for j, y in enumerate(a):
                b[i + j] += x * y
        out = b
    return out


def nonnegative(poly, end):
    # Check Bernstein coefficients on [0,end].
    n = len(poly) - 1
    for k in range(n + 1):
        assert sum(poly[j] * end**j * comb(k, j) / comb(n, j) for j in range(k + 1)) >= 0


def coefficient_proof(h, end):
    # u=s^2. In the u variable, B=sum binom(1+r,2j) u^j
    # and L=1+C=1+r*u + r*(1-r^2)*u^2*h(u)/6.
    r, p = [0, 1], [1, 1]
    c = [[0], r] + [scale([0, 1, 0, -1], x/6) for x in h]
    b = [[1]]
    deg = 2 * (len(c) - 1)
    for k in range(1, deg + 1):
        b.append(scale(prod(b[-1], [3-2*k, 1], [2-2*k, 1]), F(1, 2*k*(2*k-1))))
    for k in range(1, deg + 1):
        lhs = add(*(prod(b[i], b[k-i]) for i in range(k+1)))
        rhs = prod(p, c[k]) if k < len(c) else [0]
        terms = [prod(c[i], c[k-i]) for i in range(k+1)
                 if i < len(c) and k-i < len(c)]
        rem = scale(prod(p, r, add(*terms)), F(1, 2))
        nonnegative(add(lhs, scale(rhs, -1), scale(rem, -1)), end)
    assert all(x >= 0 for x in h) and sum(j*x for j, x in enumerate(h))*end/6 < 2


def verify_polynomials():
    for i in range(2):
        assert RATIOS[i] * RHO < MAX_R[i]
        coefficient_proof(POLYS[i], MAX_R[i])
    print("Both norm polynomials verified through degree 12")


# Use a separate fixed-point grid for the rectangle bounds.
S = 10**12


def root_floor(x):
    return isqrt(int(x*S*S))


def up(x):
    return -((-x*S)//1)


def check_slice(lo, hi, depth=10):
    size = 1 << depth
    c1, c2 = RATIOS
    g = root_floor(c1*c2)
    d = root_floor(B**2*c1*c2*(1-(hi*c1)**2)*(1-(hi*c2)**2)/36)
    rho = up(hi)
    h2 = up(hi**2)
    h4 = int(S*hi**4)

    @cache
    def bounds(k, i):
        w = F(i, size)**2
        ratio = RATIOS[k]
        h = sum(v * w**j for j, v in enumerate(POLYS[k]))

        def lower(t):
            r = ratio * t
            return 1 + r*w + r*(1-r*r)*w*w*h/6

        # Lower bounds for P_k/rho, N^2 to the power 1/2 and one factor in R.
        L = lower(lo)
        P = ratio*(1-(ratio*hi)**2)*w*w*(h-B/L)/(12*lower(hi))
        return int(S*P), root_floor(L), int(S*(1-w)/(1-lo**2*w))

    def valid(i, j, length):
        x, y = bounds(0, i), bounds(1, j)
        X, Y = bounds(0, i+length), bounds(1, j+length)
        R = X[2]*Y[2]//S
        # Upper bound the norm by K/S, using the formula for kappa squared.
        disc = 1 + isqrt((S-R)*(S*S-h4*R)*S)
        K = 1 + isqrt((S*S+h2*R+disc)//2)
        if K <= g:
            return True
        # G <= num / den. d/S bounds sqrt(d1*d2)/rho from below.
        den = x[1]*y[1]
        num = S*S + (rho*S*(i+length)*(j+length) + size**2-1)//(size**2)
        return (K-g)**2*num <= 4*d*(x[0]+y[0])*den

    def visit(i, j, length):
        if valid(i, j, length):
            return 1
        assert length > 1, (i, j, lo, hi)
        half = length//2
        return sum(visit(x, y, half) for x in (i, i+half) for y in (j, j+half))

    return visit(0, 0, size)


def verify_slices():
    leaves = 0
    pieces = 16
    for i in range(pieces):
        leaves += check_slice(RHO*i/pieces, RHO*(i+1)/pieces)
    print(pieces, "frequency intervals and", leaves, "bias rectangles verified")


if __name__ == "__main__":
    verify_polynomials()
    verify_slices()

