#!/usr/bin/env python3
"""Finite identities used in the critical-resolution proof.

Use Python 3.10+, standard library only. The checks are integral on
all residues in each tested range. They do not certify limit theorems.
"""

from collections import Counter, defaultdict
from math import comb, isqrt


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def states(x, n):
    path = [(0, x)]
    k = 0
    for _ in range(n):
        k += x & 1
        x = step(x)
        path.append((k, x))
    return path


def check_separated_mass(heights, weights):
    """If class mass exceeds the interval maximum by E, pair cost ≥ E²/4."""
    m = len(heights)
    cumulative = [0]
    for a in weights:
        cumulative.append(cumulative[-1]+a)
    ends = [min(m, i+1+isqrt(i+1)) for i in range(m)]
    bound = max(cumulative[j]-cumulative[i] for i,j in enumerate(ends))
    by_class = Counter()
    for h,w in zip(heights, weights):
        by_class[h] += w
    E = max(by_class.values()) - bound
    if E <= 0:
        return False
    cost = sum(weights[i]*weights[j]
               for i in range(m)
               for j in range(ends[i],m)
               if heights[i]==heights[j])
    assert 4 * cost >= E*E
    return True


def truncations():
    arms = excess = changes = 0
    for n in range(1,15):
        counts = Counter()
        for x in range(1 << n):
            # theta=(x+1/2)/2^n gives all dyadic cells at their midpoints.
            Xn = -x-1
            H, weights = [], []
            for m in range(1,n+1):
                Xm = -(x >> (n-m))-1
                assert Xm == Xn // (1 << (n-m))
                # Direct negative-integer truncation.
                h = states(Xm,m)[m][0]
                # Nonnegative representative of the common Haar arm.
                base = (Xn % (1 << n)) >> (n-m) << (n-m)
                k = states(base,n)[n][0]
                assert k == h
                counts[m,h] += 1
                H.append(h)
                weights.append((1+(7*m)%5)*(1+Xm*Xm%11))
                arms += 1
            changes += sum(a!=b for a,b in zip(H,H[1:]))
            excess += check_separated_mass(H, weights)
        for m in range(1,n+1):
            for h in range(m+1):
                assert counts[m,h] == (1 << (n-m))*comb(m,h)
    print("paired truncations checked:", arms)
    print("adjacent changes, positive class excesses:", changes, excess)


def stopped_moments():
    histories = steps = ties = crossed = 0
    for n in range(2,13):
        paths = [states(x,n) for x in range(1 << n)]
        for gap in range(1,n):
            errors = defaultdict(lambda: [0,0])
            for x, p in enumerate(paths):
                q = paths[(x >> gap) << gap]
                lead = p[gap][0] - q[gap][0]
                assert lead >= 0
                t, bracket = gap, 0
                while t < n and p[t][0]!=q[t][0]:
                    ind = (p[t][1]^q[t][1])&1
                    inc = (p[t+1][0]-q[t+1][0])-(p[t][0]-q[t][0])
                    assert ind == inc**2
                    bracket += ind
                    steps += 1
                    t += 1
                ties += (p[n][0]==q[n][0])
                if p[t][0]==q[t][0] and p[n]!=q[n]:
                    crossed += 1
                diff = (p[t][0]-q[t][0])-lead
                err = errors[x % (1<<gap)]
                err[0] += diff
                err[1] += diff**2-bracket
            # Condition on every possible exposed low-bit history.
            for diff, square in errors.values():
                assert diff == 0 and square == 0
                histories += 1
    print("conditional stopped-moment checks, active steps:", histories, steps)
    print("terminal count ties, early equalities without terminal fusion:", ties, crossed)


def odd_classes():
    """Exact integrated mark counts and shift-one errors for a unit-interval tail."""
    total = excess = 0
    for m in range(1,17):
        # As an elementary test of the coding identity, take a real tail of
        # density 1 on [0,1], keeping the true gap-prefix weights.
        N = 1 << m
        counts = Counter()
        mismatched = no_fusion = 0
        for k in range(N):
            x, shift = -k-1, -k
            P = states(x,m)[-1]
            Q = states(shift,m)[-1]
            if P != Q:
                no_fusion += 1
            if shift & 1:
                counts[Q[0]] += 1
                mismatched += P[0] != Q[0]
                total += 1
        assert mismatched <= no_fusion
        excess += mismatched
        for h in range(1,m+1):
            assert counts[h]==comb(m-1,h-1)
    print("odd-class density checks, shifted count changes:", total, excess)


def list_ranks():
    """Integer versions of the clamped-rank formula and list duality."""
    ranks = lists = 0
    d, L = 64, 32
    # Multiply p_h^+/2 by 2^(d+1) so every site has integer weight.
    weights = [0] + [comb(d,L-h) for h in range(1,L+1)]
    for n in range(1,13):
        for index in range(1 << n):
            H = [states((-index-1) >> (n-m),m)[-1][0] for m in range(1,n+1)]
            totals = Counter(H)
            masses = sorted((weights[h]*count for h,count in totals.items()),
                            reverse=True)
            thresholds = {0,1,weights[1]//2,weights[1],3*weights[1]//2,*masses}
            for threshold in thresholds:
                lhs = sum(max(0, z-threshold) for z in masses)
                seen = Counter()
                rhs = 0
                for h in reversed(H):
                    seen[h] += 1
                    rhs += min(weights[h], max(0, weights[h]*seen[h]-threshold))
                assert lhs == rhs
                ranks += 1
            for K in (1,2,3,5,9):
                best = min(K*x + sum(max(0,z-x) for z in masses)
                           for x in thresholds)
                assert sum(masses[:K]) == best
                lists += 1
    print("clamped-rank identities, exact list-size optima:", ranks, lists)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python without -O to retain assertions.")
    truncations()
    stopped_moments()
    odd_classes()
    list_ranks()
