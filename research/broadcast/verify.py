"""Construct and replay four-round schedules. Python 3.10+, no dependencies."""
from itertools import combinations
from random import Random

def schedule(g,k):
    A = g[0]
    S = {v: g[v] & A for v in range(1,len(g))}
    assert all(len(s) + 2*(v in A) >= k for v,s in S.items())
    inc = {a: [v for v,s in S.items() if a in s] for a in A}
    K=set(range(k))
    x={a:0 for a in A}
    while True:
        C={v:{x[a] for a in s} for v,s in S.items()}
        for a in sorted(A):
            dup=sum(any(b!=a and x[b]==x[a] for b in S[v]) for v in inc[a])
            new=next((c for c in K if sum(c in C[v] for v in inc[a])<dup),None)
            if new is not None:
                x[a]=new
                break
        else:
            break
    plan=[[] for _ in range(4)]
    used={a:set() for a in A}
    for a in A:
        plan[0].append((0,a,x[a]))
        for v in inc[a]:
            plan[1].append((a,v,x[a]))
    for v,s in S.items():
        spare=s-set({x[a]:a for a in s}.values())
        missing=K-C[v]
        for a,c in zip(spare,sorted(missing)):
            w=next(w for w in inc[a] if w not in used[a] and c in C[w])
            used[a].add(w)
            plan[2].append((w,a,c))
            plan[3].append((a,v,c))
            missing.remove(c)
        assert len(missing)<=2*(v in A)
        for t,c in enumerate(missing,1):
            plan[t].append((0,v,c))
    return plan

def replay(g,k,plan):
    known=[set(range(k))]+[set() for _ in g[1:]]
    assert len(plan)<=4
    for step in plan:
        busy=set()
        for u,v,c in step:
            assert v in g[u] and (u,v) not in busy and c in known[u]
            busy.add((u,v))
        for u,v,c in step:
            known[v].add(c)
    assert all(row==set(range(k)) for row in known)

def test(g):
    cap=min(len(g[v]&g[0])+2*(v in g[0]) for v in range(1,len(g)))
    for k in range(1,cap+1):
        replay(g,k,schedule(g,k))
    return cap

def graph(n,edges):
    g=[set() for _ in range(n)]
    for u,v in edges:
        g[u].add(v)
        g[v].add(u)
    return g

if __name__=='__main__':
    total=0
    for n in range(2,7):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            total+=test(graph(n,(e for i,e in enumerate(E) if mask>>i&1)))
    print('Exhaustive through n=6, feasible (graph,k) pairs:',total,flush=True)
    rng=Random(0)
    for i in range(250):
        n=rng.randrange(9,41)
        p=rng.uniform(.4,1)
        g=graph(n,(e for e in combinations(range(n),2) if rng.random()<p))
        k=min(len(g[v]&g[0])+2*(v in g[0]) for v in range(1,n))
        if k: replay(g,k,schedule(g,k))
    print('Random graph trials:',i+1)
