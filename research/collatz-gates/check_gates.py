"""Python 3.9+. Vertices are 0/1 or tuples of earlier vertices (NOR)."""
from itertools import product, combinations, combinations_with_replacement as triples
from functools import lru_cache
from math import isqrt
import random


def split(net):
    """Make every branching node feed two unary NOTs."""
    new, pin = [], {}
    def put(x):
        new.append(x)
        return len(new)-1
    for j,node in enumerate(net):
        curr=put(node if type(node)==int else tuple(pin[i,j] for i in sorted(set(node))))
        targets=[k for k,g in enumerate(net) if type(g)==tuple and j in g]
        for ix,dest in enumerate(targets):
            if ix+1<len(targets):
                u,v=put((curr,)), put((curr,))
                val,curr=put((u,)), put((v,))
            else:
                val=curr
            pin[j,dest]=val
    return new


def evaluate(g):
    vals=[]
    for node in g:
        vals.append(node if type(node)==int else int(not any(vals[i] for i in node)))
    return vals


@lru_cache(None)
def addresses(n,short):
    if short:  # greedy small B3 sets for exhaustive examples
        a=list(addresses(n-1,True)) if n>1 else [0]
        while len(a)<n:
            i=a[-1]+1
            while True:
                sums=list(map(sum,triples(a+[i],3)))
                if len(set(sums))==len(sums):
                    a.append(i)
                    break
                i+=1
    else:
        p=max(5,n+1)
        while any(p%d==0 for d in range(2,isqrt(p)+1)):
            p+=1
        m=3*p
        a=[i*m*m+(i*i%p)*m+i**3%p for i in range(n)]
    sums=list(map(sum,triples(a,3)))
    assert len(set(sums))==len(sums)
    return a


def step(x,B):
    if x%2==0:
        return x//2
    return (3*x+(1 if x%4==1 else B))//2


def compile_net(net,short=True):
    g=split(net)
    a=addresses(len(g),short)
    H=a[-1]+1
    edges=[(i,j) for j,v in enumerate(g) if type(v)==tuple for i in v]
    delays={a[j]-a[i] for i,j in edges}
    assert len(delays)==len(edges)
    double=set()
    for j in range(len(g)):
        kids=[k for u,k in edges if u==j]
        if len(kids)>1:
            i,k=kids
            assert g[i]==g[k]==(j,)
            double.add(a[i]+a[k]-a[j])
    assert not double.intersection(a)
    M=1<<(5*H)
    inv=pow(3,-1,M)
    q=32*inv%M
    W=sum(pow(q,d-1,M) for d in delays)%M
    B=(-1-16*W)%M
    # Three times each rational coefficient
    digits=[-2 if t in double else -1 for t in range(H)]
    for j,v in enumerate(g):
        digits[a[j]]=2-(3*(1-v) if type(v)==int else 0)
    x=0
    for v in reversed(digits):
        t=(x<<5)&(M-1)
        x=((t+((-t*(M%3))%3)*M)//3+v)&(M-1)
    x=x*inv%M+M
    return g,a,H,double,delays,B,x


def check(net,short=True):
    g,a,H,double,delays,B,x=compile_net(net,short)
    values=evaluate(g)
    target=evaluate(net)[-1]
    assert values[-1]==target and B%16==15
    gates={t:i for i,t in enumerate(a)}
    arrivals=[0]*H
    for t in range(H):
        z=arrivals[t]
        if t in gates:
            i=gates[t]
            if type(g[i])==int:
                assert z==0
                z=1-g[i]
            else:
                assert z==sum(values[j] for j in g[i])
            r=(1,0,2)[z]
            fire=values[i]
        elif t in double:
            assert z in (0,2)
            r,fire=1+z,0
        else:
            assert z in (0,1)
            r,fire=2*z,0
        for k in range(5):
            if t==H-1 and k==1:
                assert x%2==target
            assert x%2==(r==k)
            assert (x%4==3)==(fire and k==1)
            x=step(x,B)
        if fire:
            for d in delays:
                if t+d<H:
                    arrivals[t+d]+=1
    return H


def main():
    def choices(i):
        return [0,1]+[(k,) for k in range(i)]+list(combinations(range(i),2))
    count=blocks=0
    for n in range(1,5):
        for net in product(*(choices(i) for i in range(n))):
            blocks+=check(net)
            count+=1
    print('Exhaustive circuits through four vertices:',count,'blocks:',blocks)
    rng=random.Random(20261223)
    small=big=k=0
    while k<100:
        n=rng.randrange(5,9)
        g=[rng.choice(choices(i)) for i in range(n)]
        if len(split(g))<=13:
            small+=check(g)
            k+=1
    print('Random circuits, at most 13 vertices after splitting:',k,'blocks:',small)
    for p,q in product((0,1),repeat=2):
        big+=check([p,q,(0,1),(0,),(2,3)],False)
    print('Prime-address examples incl. splitters:',4,'blocks:',big)
    print('All ordinary integer trajectories matched. One odd step per block.')
if __name__=='__main__':
    main()
