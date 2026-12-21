"""Construct and round-by-round replay the one- and two-packet savings."""
from collections import deque,Counter
from itertools import combinations
from random import Random
from verify import graph

def depths(g,root,ban=None):
    d=[10**9]*len(g)
    d[root]=0
    queue=deque([root])
    while queue:
        u=queue.popleft()
        for v in g[u]:
            if ban==(u,v) or d[v]<=d[u]+1: continue
            d[v]=d[u]+1
            queue.append(v)
    return d

def check(g,t,k,b,rng,stats):
    assert b in (1,2) and t>=b+1 and k>=t*(t-1)//2+2*b
    d=depths(g,0)
    if max(d)>t: return False
    nodes=range(1,len(g))
    parent={v:rng.choice([u for u in g[v] if d[u]+1==d[v]]) for v in nodes}
    K=k-b
    last=t if b==1 else t-1
    if b==2 and any(d[v]==t and sum(d[u]==t-1 for u in g[v])<k for v in nodes): return False
    for v in nodes:
        if d[v]<=last and depths(g,0,(parent[v],v))[v]>t: return False
    plan=[[] for _ in range(K+t)]
    special=1
    missing={}
    tree={}
    def send(time,u,v,c,layer=0):
        plan[time].append((u,v,c,layer))
    for i in range(1,last+1):
        layer=[v for v in nodes if d[v]==i]
        sub={}
        for v in nodes:
            if d[v]<i: continue
            u=v
            while d[u]>i: u=parent[u]
            sub[v]=u
        links={v:{} for v in layer}
        alt={}
        for x,v in sub.items():
            for y in g[x]:
                if d[y]+1+d[x]-i>t or y==parent[x]: continue
                if d[y]<i:
                    assert x==v
                    alt[v]=y
                elif sub[y]!=v: links[v][sub[y]]=(y,x)
        chosen={}
        marked=set()
        for v in layer:
            if v in marked: continue
            marked.add(v)
            chosen[v]=None
            find=deque([v])
            while find:
                u=find.popleft()
                for w in links[u]:
                    if w in marked: continue
                    chosen[w]=u
                    marked.add(w)
                    find.append(w)
        for v,u in chosen.items():
            p=parent[v]
            for j in range(1,K+1):
                if j<special: c=tree[p,j]
                elif j>=special+b: c=j+b
                else:
                    r=j-special
                    pair=[r*2+1,r*2+2] if i==1 else [missing[p,r],j+b]
                    rng.shuffle(pair)
                    if u is not None and pair[0]==missing[u,r]: pair.reverse()
                    missing[v,r],c=pair
                tree[v,j]=c
                send(j+i-1,p,v,c)
        for v,u in chosen.items():
            if u is None and links[v]:
                u=next(w for w in links[v] if chosen[w]==v)
            for r in range(b):
                c=missing[v,r]
                if u is None:
                    send(special+r+i-1,alt[v],v,c,i)
                else:
                    y,x=links[v][u]
                    when=special+r+d[y]
                    send(when,y,x,c,i)
                    while x!=v:
                        when+=1
                        send(when,x,parent[x],c,i)
                        x=parent[x]
        special+=t-i
    if b==2:
        for v in nodes:
            if d[v]==t:
                for c,u in enumerate([u for u in g[v] if d[u]==t-1][:k],1):
                    send(K+t-1,u,v,c)
    known=[set(range(1,k+1))]+[set() for _ in nodes]
    for time,step in enumerate(plan):
        busy=set()
        layers=set()
        for u,v,c,i in step:
            assert v in g[u] and (u,v) not in busy and c in known[u],(time,u,v,c,i,b,t,k)
            busy.add((u,v))
            if i: layers.add(i)
        stats['overlap_rounds']+=len(layers)>1
        for u,v,c,i in step: known[v].add(c)
    assert all(len(row)==k for row in known)
    stats['cases']+=1
    stats['savings_'+str(b)]+=1
    return True

if __name__=='__main__':
    rng=Random(187)
    stats=Counter()
    for t in range(2,10):
        for _ in range(120):
            n=rng.randint(6,55)
            p=rng.uniform(.07,.72)
            g=graph(n,(e for e in combinations(range(n),2) if rng.random()<p))
            for b in range(1,min(2,t-1)+1):
                k=t*(t-1)//2+2*b
                check(g,t,k,b,rng,stats)
    # Deliberately exercise the overlap with a length-t return and another parent.
    for t in range(3,10):
        k=t*(t-1)//2+4
        # A cycle of length t+1, plus a degree-two vertex attached to two roots.
        E=list(zip(range(t+1),list(range(1,t+1))+[0]))+[(1,t+1),(t,t+1)]
        g=graph(t+2,E)
        check(g,t,k,2,rng,stats)
    print(stats)
