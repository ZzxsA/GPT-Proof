"""Verify the compressed metric used in square.md, with all allowed type pairs.
A superset of possible moves is used, so passing the checks covers arbitrary
choices of branches. This is a finite parameter check, not an asymptotic proof.
"""
from heapq import heappush,heappop
from collections import defaultdict

def test(t):
    M={0:-1}
    L={i:t-i for i in range(1,t)}
    for i in L: M[i]=M[i-1]+1+2*L[i]
    assert M[t-1]==t*t-2
    group=defaultdict(list)
    adj=defaultdict(list)
    ext={}
    for i in L:
        for h in range(1,M[i]+1):
            group[i].append((i,h))
            if h<=2*L[i]+1: ext[i,h]=1+(h>2*L[i])
            else:
                a=(i-1,h-2*L[i]-1)
                assert a in group[i-1]
                adj[a].append(((i,h),1,False))
                adj[i,h].append((a,1,False))
    for i in L:
        for v in group[i]:
            for w in group[i]:
                a=abs(v[1]-w[1])
                adj[v].append((w,max(a,2*L[i]-a),True))
    for v in adj:
        if len(v)!=2: raise AssertionError
    pairs=0
    shortest=t+1
    for target in list(adj):
        i,h=target
        start=(target,False)
        dist={start:0}
        todo=[(0,start)]
        while todo:
            d,(v,used)=heappop(todo)
            if dist[v,used]!=d: continue
            j,g=v
            if used or i!=j:
                pairs+=1
                assert d>=2*L[j]-(g-h),(t,target,v,d)
            for w,c,side in adj[v]:
                if w[1]<h: continue
                new=(w,used or side)
                if d+c<dist.get(new,10**6):
                    dist[new]=d+c
                    heappush(todo,(d+c,new))
    goal=(t-1,M[t-1])
    dist={goal:1}
    todo=[(1,goal)]
    while todo:
        d,v=heappop(todo)
        if dist[v]!=d: continue
        shortest=min(shortest,d+1+v[1],d+ext.get(v,1000000))
        for w,c,_ in adj[v]:
            if d+c<dist.get(w,10**6):
                dist[w]=d+c
                heappush(todo,(d+c,w))
    assert shortest==t
    return len(adj),pairs,shortest,sum(min(h,2*L[i]) for i,h in adj)+1

if __name__=='__main__':
    for t in range(2,12):
        print('T, types, comparisons, distance, sufficient k:',t,*test(t),flush=True)
