"""Exact checks on finite cap trees. Python 3.10+ standard library.

No asymptotic assertion is tested by this program. The three decompositions
check counts, boundary flux, and terminal vertex sets at rational heights.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def T(x, k=1):
    return (3*x+k)//2 if x & 1 else x//2


def h2(x, k):
    """Residue at the final doubling, rescaled for the sign/scale control."""
    return (2*x*pow(k, -1, 3)) % 3


def targets(X, k):
    """Include all cycles, including the cycle through 1."""
    seen = set()
    sinks = set()
    cycles = set()
    for a in range(1, int(X)+1):
        if a in seen:
            continue
        path = {}
        x = a
        while x <= X and x not in seen and x not in path:
            path[x] = len(path)
            x = T(x, k)
        if x > X:
            sinks.add(next(reversed(path)))
        if x in path:
            cycles.add(min(list(path)[path[x]:]))
        seen.update(path)
    return sinks, cycles


def inverse(X, z, theta, k=1):
    """Evaluate the two affine inverse recurrences from the target."""
    stack = [(z, F(z))]
    out = {}
    while stack:
        x, H = stack.pop()
        assert x not in out and H <= X
        out[x] = (H, F(h2(x, k), 2*H) if 2*H > X else F(0))
        if 2*x != z and 2*H <= X:
            stack.append((2*x, 2*H))
        if (2*x-k) % 3 == 0 and 2*x > k and (2*x-k)//3 != z:
            if (2*H-theta*k)/3 <= X:
                stack.append(((2*x-k)//3, (2*H-theta*k)/3))
    return out


def forward(X, theta, k=1):
    """One scan from the actual starts with products and first hits only."""
    assert k > 0 or theta == 1
    sinks, cycles = targets(X, k)
    Z = sinks | cycles
    assert all(z & 1 for z in Z)
    out = {z: {} for z in Z}
    cuts = {z: defaultdict(dict) for z in Z}
    equal = 0
    for a in range(1, int(X)+1):
        path = []
        x, C = a, F(1)
        while x not in Z:
            path.append((x, C))
            if x & 1:
                C *= F(3*x+k,3*x)
            x = T(x, k)
            assert x <= X and len(path) <= X
        z = x
        path.append((z, C))
        heights = [v*(theta+(1-theta)*C/D) for v,D in path]
        peak = max(heights)
        if peak > X:
            continue
        equal += (peak == X)
        H = heights[0]
        value = (H, F(h2(a, k), 2*H) if 2*H > X else F(0))
        out[z][a] = value
        i = min(range(len(path)), key=lambda i: (path[i][0]**8) << i)
        b = path[i][0]
        cuts[z][b][a] = value
    return out, cuts, equal


def split(X, theta):
    """Reverse through all allowed cut points, then run guarded trees."""
    sinks, cycles = targets(X, 1)
    answer = {z: {} for z in sinks | cycles}
    for b in range(1, int(X)+1):
        x, j, C = b, 0, F(1)
        path = [(x,C)]
        while x not in answer and (x**8 << j) >= b**8:
            if x & 1:
                C *= F(3*x+1,3*x)
            x = T(x)
            j += 1
            path.append((x,C))
        if x not in answer or (x**8 << j) < b**8:
            continue
        if any(v*(theta+(1-theta)*C/D) > X for v,D in path):
            continue
        z = x
        y = b*(theta+(1-theta)*C)
        bucket = answer[z][b] = {}
        # In the extension keep the affine word data Y and A explicitly.
        stack = [(b, F(1), F(0), 0)]
        while stack:
            v, A, Y, depth = stack.pop()
            assert v*A == b-Y
            H = (y-theta*Y)/A
            if H > X or (depth and v**8 <= (b**8 << depth)):
                continue
            assert v not in bucket
            bucket[v] = (H, F(h2(v,1), 2*H) if 2*H > X else F(0))
            stack.append((2*v, A/2, Y, depth+1))
            if v%3 == 2:
                stack.append(((2*v-1)//3, 3*A/2, Y+A/2, depth+1))
    return answer


def test_trees():
    caps = set(map(F, range(2,42))) | {F(5,2), F(20,3), F(55,4), F(81,2),
                 F(64), F(729,4), F(256), F(512), F(1024), F(2048)}
    thetas = [F(0),F(1,2**45),F(1,11),F(1,3),F(1,2),F(2,3),F(15,16),F(1)]
    n = visits = eq = 0
    for X, theta in product(sorted(caps), thetas):
        out, cuts, equal = forward(X, theta)
        assert split(X,theta) == cuts, (X,theta)
        for z, tree in out.items():
            assert tree == inverse(X,z,theta), (X,z,theta)
            n += 1
            visits += len(tree)
        eq += equal
        if theta == 1:
            assert sum(map(len,out.values())) == int(X)
    print("caps, parameters, targets, visits, peak equalities:",
          len(caps),len(thetas),n,visits,eq)


def controls():
    # The +5 component meeting 5 is an exact scaled copy.
    scaled = neg = 0
    for X in (F(10), F(97,2), F(257), F(512), F(1017)):
        for theta in (F(0),F(1,2**50),F(1,7),F(1,2),F(1)):
            tt = inverse(X,1,theta)
            assert inverse(5*X,5,theta,5) == {5*x:(5*H,w/5) for x,(H,w) in tt.items()}
            scaled += len(tt)
        out, _, _ = forward(X,F(1),-1)
        assert {1,5}.issubset(out)
        for z in out:
            assert out[z] == inverse(X,z,F(1),-1)
            neg += len(out[z])
    print("+5 scaled visits, -1 true-height visits:", scaled,neg)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    test_trees()
    controls()
