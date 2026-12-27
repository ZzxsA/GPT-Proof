"""Exact finite checks of the block arithmetic in the paper.

Standard library only. Tests identities on finite examples, not asymptotic
estimates. Signed residues are in the same orientation as real trajectories.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import comb
from random import Random

counts = defaultdict(int)


def iterate(x, sign, b):
    e = []
    for _ in range(b):
        bit = x % 2
        e.append(bit)
        x = ((1 + 2*bit)*x + sign*bit)//2
    return tuple(e), x


def affine(e, sign):
    d = m = 1
    c = 0
    for bit in e:
        m *= 1+2*bit
        c = (1+2*bit)*c + d*sign*bit
        d *= 2
    return m, c, d


def transition(v, b, c, d, size):
    w = [F()]*size
    inv = pow(d, -1, size)
    for i, p in enumerate(v):
        w[(inv*(b*i+c)) % size] += p
    assert sum(w) == sum(v)
    return w


def lift(v, a):
    return [x/a for _ in range(a) for x in v]


def conditional_layer(prev, sign):
    # Solve nu = (B1)_* prev/2 + (B0)_* nu/2 using the finite order of B0.
    q = len(prev)*3
    order = 2*(q//3)
    w = transition(prev, 3, sign, 2, q)
    v = [F()]*q
    for g in range(order):
        factor = F(2**(order-g-1), 2**order-1)
        v = [a + factor*b for a, b in zip(v, w)]
        w = transition(w, 1, 0, 2, q)
    assert sum(v) == 1
    assert [sum(v[i::len(prev)]) for i in range(len(prev))] == prev
    counts['stationary layers'] += 1
    return v


def check_words():
    for sign in (1, -1):
        nu = [[F(1)]]
        for k in range(1, 6):
            v = conditional_layer(nu[-1], sign)
            nu.append(v)
            q = 3**k
            for b in range(1, min(k, 4)+1):
                total = [F()]*q
                words = list(product((0, 1), repeat=b))
                for e in words:
                    j = sum(e)
                    m, c, d = affine(e, sign)
                    assert m == 3**j and d == 2**b
                    base = transition(v, m, c, d, q)
                    total = [a + h/d for a, h in zip(total, base)]
                    incoming = lift(nu[k-j], m)
                    assert transition(incoming, m, c, d, q*m) == lift(base, m)
                    counts['uniform-lift identities'] += 1
                assert total == v
                counts['grouped stationary identities'] += 1
                # Check all classes modulo d*q and two consecutive lifts.
                classes = set()
                for x in range(1, 2**b*q+1):
                    e, y = iterate(x, sign, b)
                    m, c, d = affine(e, sign)
                    assert m*x+c == d*y
                    assert ((m*(x % q)+c)*pow(d, -1, q*m)-y) % (m*q) == 0
                    classes.add((e, x % q))
                    e1, y1 = iterate(x+d*q, sign, b)
                    assert e1 == e and y1-y == m*q
                    counts['parity and trit classes'] += 1
                assert len(classes) == d*q


def energy_coeff(rows, scale, weights):
    # Coefficients of the weighted squared Fourier polynomial.
    z = defaultdict(F)
    for row, p in zip(rows, weights):
        for j, x in enumerate(row):
            for i, y in enumerate(row):
                z[j-i] += p*x*y/scale**2
    return {j:x for j, x in z.items() if x}


def check_folds():
    rng = Random(733021)
    for n in (53, 74, 97):
        v = [F(rng.randrange(-10, 11), 10) for _ in range(n)]
        for q in (1, 3, 5, 9):
            num = [rng.randrange(1, 10) for _ in range(q)]
            w = [F(x, sum(num)) for x in num]
            length = F(5*n+1, 5*q)  # use nonintegral nominal cutoffs
            rows = [v[r::q] for r in range(q)]
            c = energy_coeff(rows, length, w)
            for a in (2, 3, 4, 7):
                if a > length:
                    continue
                fold = {i//a:a*x for i, x in c.items() if i % a == 0}
                sub = [v[r::(q*a)] for r in range(q*a)]
                assert fold == energy_coeff(sub, length/a, lift(w, a))
                counts['Fourier folding polynomial identities'] += 1


if __name__ == '__main__':
    check_words()
    check_folds()
    for label, count in sorted(counts.items()):
        print(f'{count:6}  {label}')
