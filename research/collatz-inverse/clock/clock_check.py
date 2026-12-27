#!/usr/bin/env python3
"""Finite exact identities and illustrative one-time histograms for main.tex.
Use standard Python 3 with assertions enabled. All counts are integers.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, sqrt

def shortcut(x):
    return (3*x+1)//2 if x&1 else x//2

def exact_floor(n):
    # floor(2n/log_2(4/3)) without floating point.
    t=0
    while (3**(t+1)) << (2*n) >= 4**(t+1):
        t+=1
    return t

def terminal():
    checks=0
    for n in range(97):
        for j in range(n+1):
            h=(1 if j==0 else sum(comb(t-1,j-1) for t in range(j,n+1)))
            assert h==comb(n,j)
            checks+=1
    print("Exact terminal-zero convolution identities",checks)

def forward(x,d):
    path=[x]
    for _ in range(d):
        path.append(shortcut(path[-1]))
    return path

def split():
    pairs=ties=0
    for x in range(1,1601):
        path=forward(x,32)
        scores=[y**8 << i for i,y in enumerate(path)]
        for d in range(33):
            target=path[d]
            j=scores.index(min(scores[:d+1]))
            valid=[]
            for n in range(d+1):
                if all(scores[i]>scores[n] for i in range(n)) and all(
                        ((path[n+i]**8)<<i)>=path[n]**8 for i in range(d-n+1)):
                    valid.append(n)
            assert valid==[j]
            assert forward(path[j],d-j)[-1]==target
            pairs+=1
            ties+=scores[:d+1].count(scores[j])>1
    assert not ties
    print("Finite splits",pairs,"including tied minima",ties)

def inverse_records(b,nmax):
    # tuple (start, date, #odd, accumulated offset)
    stack=[(b,0,0,F(0))]
    while stack:
        x,n,j,Y=stack.pop()
        assert x==(b-Y)*F(1<<n,3**j)
        assert F(1,x)==F(3**j,1<<n)/(b-Y)
        yield (x,n,j,Y)
        if n<nmax:
            stack.append((2*x,n+1,j,Y))
            if x%3==2:
                z=(2*x-1)//3
                if z**8 > (b**8 << (n+1)):
                    stack.append((z,n+1,j+1,Y+F(3**j,1<<(n+1))))

def exact_records():
    nmax=15
    bmax=120
    data={b:list(inverse_records(b,nmax)) for b in range(1,bmax+1)}
    total=0
    for X in (1,2,3,4,6,8,12,17,31,64,127,256,383,511):
        back={}
        for b,paths in data.items():
            for x,n,j,Y in paths:
                if X<=x<3*X:
                    assert X<=(b-Y)*F(1<<n,3**j)<3*X
                    assert (b-Y)*F(1<<n,3**(j+1))<X and 3*x>=3*X
                    assert (x,n) not in back
                    back[x,n]=(b,j,F(3**j,1<<n)/(b-Y))
        front={}
        for x in range(X,3*X):
            best=None
            odd=0
            for n,b in enumerate(forward(x,nmax)):
                score=b**8 << n
                if best is None or score<best:
                    best=score
                    if b<=bmax:
                        front[x,n]=(b,odd,F(1,x))
                odd+=b%2
        assert back==front
        total+=len(front)
    print("Harmonic record counts and weights",total)

def finite_predecessors():
    """Compare first entrances to nonrepeating outputs against record sums."""
    D=40
    tested=0
    for X in (31,64,97,211):
        direct=Counter()
        records=Counter()
        decomposed=Counter()
        for x in range(X,3*X):
            path=forward(x,D)
            best=None
            for t,b in enumerate(path):
                score=b**8 << t
                if best is None or score<best:
                    records[b,t]+=F(1,x)
                    best=score
                assert (b<=2) == (4 in path[:t])
            for y in set(path):
                direct[y]+=F(1,x)
        for (b,t),weight in records.items():
            for k,z in enumerate(forward(b,D-t)):
                if (z**8 << k) < b**8:
                    break
                decomposed[z]+=weight
        assert set(direct)==set(decomposed)
        for z in direct:
            if z not in forward(z,D)[1:]:
                assert direct[z]==decomposed[z]
                tested+=1
    print("First-visit mass checks outside short returns",tested)


def histograms():
    print("n d starts outside{1,2} largest_count collision_numerator",
          "outside_fraction sqrt(n)*max sqrt(n)*collision")
    for n in (4,7,10,13,16,19):
        X=1<<n
        d=exact_floor(n)
        final=5*n
        assert d<=final
        h1=Counter()
        h2=Counter()
        for x in range(X,3*X):
            y=x
            for i in range(d):
                y=shortcut(y)
                if y<=2:
                    break
            if y>=3:
                h1[y]+=1
                for i in range(d,final):
                    y=shortcut(y)
                if y>=3:
                    h2[y]+=1
        for t,m in ((d,h1),(final,h2)):
            total=2*X
            mass=sum(m.values())
            largest=max(m.values(),default=0)
            numerator=sum(count**2 for count in m.values())
            assert numerator<=largest*mass<=total**2
            print(n,t,total,mass,largest,numerator,
                  f"{mass/total:.7f}",f"{sqrt(n)*largest/total:.7f}",
                  f"{sqrt(n)*numerator/total**2:.7f}")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to retain assertions.")
    terminal()
    split()
    exact_records()
    finite_predecessors()
    histograms()
