"""Illustrate the shift law on random Haar starts. Standard Python only.

All orbit tests use exact integer arithmetic. The last column is a
fixed-ratio limit, not an error guarantee at these finite n.
"""
from random import Random
from math import pi, asin, log2, sqrt

rho_c = 1 - log2(3)/2


def fused(x, h, n):
    y = x + h
    d = 0
    for _ in range(n):
        ex, ey = x&1, y&1
        d += ey - ex
        x = ((3*x+1) if ex else x) >> 1
        y = ((3*y+1) if ey else y) >> 1
        if x == y:
            return d == 0
    return False


if __name__ == "__main__":
    rng = Random(2026122703)
    print("n rho trials nonfusions nonfusion_rate arcsine_limit")
    for n, trials in [(256, 1600), (1024, 1000), (4096, 400)]:
        for j in (1, 2, 4, 6, 8):
            rho = j/32
            k = n*j//32
            count = sum(not fused(rng.getrandbits(n), 1+rng.getrandbits(k), n)
                        for _ in range(trials))
            limit = (2/pi)*asin(sqrt(min(1, rho/rho_c)))
            print(n, rho, trials, count, round(count/trials, 4), round(limit,4),
                  flush=True)
