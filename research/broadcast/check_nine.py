"""Verify the 8-round schedule at T=3,k=9 using only its structural hypotheses."""
from itertools import combinations
from collections import Counter,deque
from random import Random
from verify import graph
from check_threshold import depths

def run(g,rng,stats):
    d=depths(g,0)
    assert max(d)<=3
    A,B,C=({v for v in range(len(g)) if d[v]==i} for i in (1,2,3))
    aux={v:(g[v]&A).copy() for v in A}
    for v in B:
        for u in g[v]&A:
            aux[u]|=(g[v]&A)-{u}
    if not all(aux.values()): return False
    color={}
    for v in A:
        if v in color: continue
        color[v]=rng.randrange(2)
        todo=deque([v])
        while todo:
            a=todo.popleft()
            for b in aux[a]:
                if b not in color:
                    color[b]=1-color[a]
                    todo.append(b)
    rich={v for v in B if len(A&g[v])>=2}
    single=B-rich
    if any(not (B&g[v]) for v in single): return False
    if any(len(B&g[v])<9 for v in C): return False
    parent={v:rng.choice(sorted(g[v]&A)) for v in B}
    for v in B: color[v]=color[parent[v]]
    Y=set()
    row=list(single)
    rng.shuffle(row)
    for v in row:
        if not (g[v]&Y): Y.add(v)
    X=B-Y
    out=[[] for _ in range(9)]
    def send(t,a,b,c):
        out[t].append((a,b,c))
    for a in A:
        for j in range(3):
            send(1+j,0,a,1+2*j+color[a])
            send(4+j,0,a,7+j)
            for v in g[a]&(A|rich):
                send(2+j,a,v,1+2*j+color[a])
            if j!=2:
                for v in g[a]&single: send(2+j,a,v,1+2*j+color[a])
            for v in g[a]&rich:
                if any(color[w]!=color[a] for w in g[v]&A):
                    send(3+j,v,a,2+2*j-color[a])
    for v in B:
        p=parent[v]
        c=color[v]
        if v in Y:
            for j,k in enumerate([2-c,4-c,8,9],4): send(j,p,v,k)
        elif v in rich:
            q=next(iter((g[v]&A)-{p}))
            for j,k in enumerate([4-c,6-c,2-c],5): send(j,p,v,k)
            for j,k in enumerate([7,8,9],5): send(j,q,v,k)
        else:
            for j,k in enumerate([5+c,7,6-c,9],4): send(j,p,v,k)
        for w in g[v]&B:
            send(3,v,w,1+c)
            send(4,v,w,3+c)
            if (w in X)!=(v in X):
                for j,k in enumerate([5+c,7,6-c] if v in X else [2-c,4-c,8],5):
                    send(j,v,w,k)
    for v in C:
        for k,w in enumerate(sorted(g[v]&B)[:9],1): send(8,w,v,k)
    want=set(range(1,10))
    known=[want.copy()]+[set() for _ in g[1:]]
    for t,step in enumerate(out):
        occupied=set()
        for u,v,c in step:
            assert c in known[u] and v in g[u] and (u,v) not in occupied,(t,u,v,c)
            occupied.add((u,v))
        for u,v,c in step: known[v].add(c)
    assert all(row==want for row in known)
    stats.update({'passed':1,'rich':len(rich),'single_X':len(X-rich),'single_Y':len(Y),'C':len(C)})
    return True

if __name__=='__main__':
    rng=Random(71)
    stats=Counter()
    for _ in range(1200):
        n=rng.randrange(8,28)
        m=rng.randrange(9,33)
        A=range(1,n+1)
        B=range(n+1,n+m+1)
        edges=[(0,a) for a in A]
        pa=rng.random()
        pb=rng.uniform(.15,.8)
        edges.extend((u,v) for u,v in combinations(A,2) if rng.random()<pa)
        edges.extend((u,v) for u,v in combinations(B,2) if rng.random()<pb)
        ratio=rng.random()
        for v in B:
            edges.extend((u,v) for u in rng.sample(A,1 if rng.random()<ratio else rng.randint(2,n)))
        for c in range(n+m+1,n+m+6):
            edges.extend((u,c) for u in rng.sample(B,9))
        run(graph(n+m+6,edges),rng,stats)
    print(stats)
