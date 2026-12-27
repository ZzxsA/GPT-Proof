#!/usr/bin/env python3
"""Check every dual transport inequality for three rising gaps.

Author ChatGPT (OpenAI). Thanks to ZzxsA for initiating and supporting the
research. Standard Python 3, no third-party dependencies. All bounds and
all flow arithmetic are exact integers or rationals. Run without -O.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial

assert __debug__
D = 27
q = 16
scale = 10**12
s = scale * 3 // 25
threshold = D * 79 * scale // 10000
nodes = flows = 0


def costs():
    """Minimize three-gap extra time plus the terminal first-trit penalty."""
    best = [100] * D
    for u in range(D):
        source = (3 * u * pow(4, -1, 3*D) - 1) % (3*D)
        for word in product(range(1, 7), repeat=3):
            z = source
            for g in word:
                a = (z << g) - 1
                if a % 3 or not a % 9:
                    break
                z = a // 3
            else:
                best[u] = min(best[u], sum(word) - 3 + (z % 3 == 1))
    assert max(best) == 6 and best[0] == 0
    return best


def exp_high(k):
    """Upper bound for scale*(exp(.12*k/q)-1)."""
    x = Q(3*k, 25*q)
    assert abs(x) < 1
    value = Q(0)
    for j in range(1, 20):
        value += x**j / factorial(j)
    return int((value + Q(3, factorial(20))) * scale // 1) + 1


c = costs()
C = [[c[(i-j) % D] for j in range(D)] for i in range(D)]
M = max(c)
E = [[exp_high(q*i-k) for i in range(M+1)] for k in range(M*q+1)]


def flow(graph, start, end):
    """Any feasible flow certifies a cut lower bound. Use Dinic's algorithm."""
    value = 0
    while True:
        depth = [-1] * len(graph)
        depth[start] = 0
        queue = [start]
        for i in queue:
            for j, cap, reverse in graph[i]:
                if cap > 0 and depth[j] < 0:
                    depth[j] = depth[i] + 1
                    queue.append(j)
        if depth[end] < 0:
            return value, depth
        pos = [0] * len(graph)

        def push(i, amount):
            if i == end:
                return amount
            while pos[i] < len(graph[i]):
                arc = graph[i][pos[i]]
                j, cap, rev = arc
                if cap and depth[j] == depth[i]+1:
                    y = push(j, min(amount, cap))
                    if y:
                        arc[1] -= y
                        graph[j][rev][1] += y
                        return y
                pos[i] += 1
            return 0

        while True:
            y = push(start, 1000*scale)
            if not y:
                break
            value += y


def bound(L, U, P, k):
    global flows
    flows += 1
    start = 2 * D * M
    end = start + 1
    graph = [[] for _ in range(end+1)]

    def link(i, j, cap=1000*scale):
        assert cap >= 0
        graph[i].append([j, cap, len(graph[j])])
        graph[j].append([i, 0, len(graph[i])-1])

    # Node Mi+h-1 is the test phi_i >= h. Add DM for psi_i >= h.
    offset = D*M
    B = 0
    for i in range(D):
        B += E[k][U[i]] - s*(q*P[i]-k)//q
        for h in range(P[i]+1, M+1):
            y = offset+M*i+h-1
            link(y, end, s)
            if h > P[i]+1:
                link(y, y-1)
        for h in range(L[i]+1, U[i]+1):
            x = M*i+h-1
            link(start, x, E[k][h]-E[k][h-1])
            if h > L[i]+1:
                link(x, x-1)
            for j in range(D):
                v = h-C[i][j]
                if v > P[j]:
                    link(x, offset+M*j+v-1)
    # Verify a feasible flow, independently of the augmenting-path search.
    initial = [[arc[1] for arc in row] for row in graph]
    val, depth = flow(graph, start, end)
    for i, row in enumerate(graph):
        net = 0
        for k0, (j, cap, rev) in enumerate(row):
            assert cap >= 0
            assert graph[j][rev] == [i, initial[i][k0]+initial[j][rev]-cap, k0]
            net += initial[i][k0]-cap
        assert net == val*(int(i == start)-int(i == end))
    choices = [L[i]+sum(depth[M*i+h-1] >= 0
                        for h in range(L[i]+1, U[i]+1))
               for i in range(D)]
    return B-val, choices


def verify(L, U):
    """Split a box only when no tried tangent gives the desired bound."""
    global nodes
    nodes += 1
    P = [max(L[i]-C[i][j] for i in range(D)) for j in range(D)]
    a, b = 0, M*q
    low, high = L, U
    while a <= b:
        k = (a+b)//2
        z, choice = bound(L, U, P, k)
        if z <= threshold:
            return
        # These choices are heuristics only. No box is discarded here.
        if sum(E[k][i] for i in choice) > 0:
            a, high = k+1, choice
        else:
            b, low = k-1, choice
    idx = [i for i in range(D) if U[i] > L[i]]
    assert idx, L
    i = max(idx, key=lambda j: 10*(high[j]-low[j])+U[j]-L[j])
    mid = min(U[i]-1, max(L[i], (high[i]+low[i])//2))
    A, B = U[:], L[:]
    A[i], B[i] = mid, mid+1
    verify(L, A)
    verify(B, U)


def log_interval(x):
    t = (Q(x)-1) / (Q(x)+1)
    assert 0 <= t <= Q(1, 2)
    lo = 2 * sum(t**j / j for j in range(1, 140, 2))
    return lo, lo + 2*t**141/(141*(1-t*t))


def constants():
    a = Q(2057, 1000)
    b, B = log_interval(2)
    h, H = log_interval(3)
    K = h/(a*B-h)
    R = h*(1+K)
    F = a*log_interval(a)[0] - (a-1)*log_interval(a-1)[1]-H
    assert F > 0 and K > 0
    delta = H-K*F
    kap = (delta + Q(79, 30000)) / Q(3, 25)
    assert kap < Q(4405, 100000)
    dmax = H*(1+H/(a*b-H))+(1+Q(4405, 100000))*B
    assert (R+h)/dmax > Q('1.06803')
    assert R/dmax > Q('0.86868')
    print('peak exponent > 1.06803, count exponent > 0.86868')


if __name__ == '__main__':
    print('costs', c)
    verify([0]*D, c[:])
    assert (nodes, flows) == (415, 2363)
    print('verified boxes', nodes, 'flows', flows, 'capacities and conservation checked')
    constants()
