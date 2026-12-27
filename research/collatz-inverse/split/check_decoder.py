"""A deterministic decoder and independent tests, Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from random import Random

def score(j,d):
    # exp(3*s), represented exactly.
    return F(27**j,1<<(6*d-4*j))

def threshold(m):
    return m*m.bit_length()

def decode(y,m,stats=None):
    """Return a word from m low trits."""
    if m<1:raise ValueError("positive precision required")
    y%=3**m
    B=threshold(m)
    L=((m+1)**12-1).bit_length()
    H=((m+1)**24-1).bit_length()
    parents=[(None,None)]
    retained=[(0,0,0)]
    best,index=F(1),0
    n=1
    for j in range(1,m+1):
        upcoming=[]
        for t,d,C in retained:
            for e in range(1,L+1):
                D=(C<<e)+n
                if D>B*3*n:break
                if (D-(y<<(d+e)))%(3*n)==0:
                    upcoming.append((t,e,d+e,D))
        if not upcoming:break
        low=min(v for _,_,v,_ in upcoming)
        retained=[]
        for t,e,d,C in upcoming:
            if d>low+H:continue
            u=len(parents)
            parents.append((t,e))
            retained.append((u,d,C))
            s=score(j,d)
            if s>best:best,index=s,u
        if stats is not None:stats.append((j,len(retained),(B+1)*(H+1)))
        assert len(retained)<=(B+1)*(H+1)
        n*=3
    answer=[]
    while index:
        index,e=parents[index]
        answer.append(e)
    return tuple(reversed(answer))

def code(w):
    # Use the affine composition in the opposite direction from decode.
    z=0
    m=3**len(w)
    for e in reversed(w):z=(1+3*z)*pow(2,-e,m)%m
    return z

@lru_cache(None)
def shortest(j,y):
    # All legal first gaps have representatives in [1, 2*3^(j-1)].
    if j==0:return 0
    if y%3==0:return 10**12
    n=3**(j-1)
    return min(e+shortest(j-1,((y<<e)-1)//3%n)
               for e in range(1,2*n+1) if (y<<e)%3==1)

def check():
    assert code((7,1))==code((1,7)) and code((7,1,1))!=code((1,7,1))
    for b in range(128):
        def witness(extra):
            y=1
            w=[]
            for i in range(b+1):
                e=next(g for g in range(1,7) if (y<<g)%9==4)
                if i==0:e+=extra
                y=((y<<e)-1)//3
                assert y%3==1
                w.append(e)
            assert sum(w)<=6*len(w)+6
            return w
        v,w=witness(0),witness(6)
        assert v[0]!=w[0] and code(v)==code(w)==1
    print("ambiguity witnesses",128)
    checked=0
    for m in range(1,6):
        for y in range(3**m):
            w=decode(y,m)
            assert code(w)==y%3**len(w)
            d=[shortest(j,y%3**j) for j in range(m+1)]
            best=max(score(j,v) for j,v in enumerate(d) if v<10**12)
            assert best==score(len(w),sum(w))
            checked+=1
    print("pruned vs exhaustive optimal scores",checked)
    rng=Random(27891)
    sizes=[]
    for m in (8,13,21,34,55):
        for _ in range(6):
            k=rng.randrange(m+1)
            w=[]
            for _ in range(k):
                e=1
                while rng.randrange(4)==0:e+=1
                w.append(e)
            y=code(w)+3**k*rng.randrange(3**(m-k))
            v=decode(y,m,stats=sizes)
            assert code(v)==y%3**len(v)
            # If the planted prefix has passed the pruning tests, a
            # competitor at least as good must have been considered.
            C=d=0
            legal=True
            for i,e in enumerate(w,1):
                C=(C<<e)+3**(i-1)
                d+=e
                legal &= (C<=threshold(m)*3**i and
                          e<=((m+1)**12-1).bit_length() and
                          d-i<=((m+1)**24-1).bit_length())
            if legal:assert score(len(v),sum(v))>=score(k,sum(w))
    print("tested partial words",30,"retained levels",len(sizes))
    print("largest retained list",max(s for _,s,_ in sizes))

if __name__=="__main__":
    check()
