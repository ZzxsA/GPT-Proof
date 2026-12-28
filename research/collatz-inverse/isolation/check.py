"""Exact finite tests for affine pairs and nonmerger affinities."""
from fractions import Fraction as F
from math import gcd

def bits(x,n):
    s=[]
    for _ in range(n):
        p=x%2
        s.append(p)
        x=(3**p*x+p)//2
    return tuple(s)

def valuation(n,p):
    if isinstance(n,F):
        return valuation(n.numerator,p)-valuation(n.denominator,p)
    assert n
    i=0
    while n%p==0:
        i+=1
        n//=p
    return i

def offset(v):
    c=0
    for i,p in enumerate(v):
        c=3**p*c+2**i*p
    return c

def states(a,b,u,v,w):
    c,t=F(a,b),F(u,b)
    result=[(c,t)]
    for p,q in zip(v,w):
        assert t.denominator%2 and t.numerator%2==(p^q)
        c*=F(3**q,3**p)
        t=(3**q*t+q-c*p)/2
        if c==1:
            assert t.denominator==1
        if result[-1]==(1,0):
            assert c==1 and t==0
        result.append((c,t))
    return result

def localcheck(a,b,u,v,w):
    n=len(v)
    st=states(a,b,u,v,w)
    c,t=st[n]
    assert 2**n*t==3**sum(w)*F(u,b)+offset(w)-c*offset(v)
    m=n//2
    z=st[m]
    assert z[1]==F(2**(n-m),3**sum(w[m:]))*t-F(offset(w[m:]),3**sum(w[m:]))+z[0]*F(offset(v[m:]),3**sum(v[m:]))
    # Select disjoint pairs with unequal slope and one input one.
    groups={-1:[],0:[],1:[]}
    for i in range(0,n-1,2):
        r=st[i][0]
        if r==1 or sum(v[i:i+2])!=1 or v[i:i+2]!=w[i:i+2]:
            continue
        value=valuation(r,3)
        coeff=2**i * 3**sum(w[i+2:]) * (1-r)
        def flip(s):
            return s[:i]+s[i:i+2][::-1]+s[i+2:]
        delta=offset(flip(w))-offset(w)-c*(offset(flip(v))-offset(v))
        assert abs(delta)==abs(coeff)
        groups[(value>0)-(value<0)].append(valuation(coeff,3))
    for row in groups.values():
        assert all(x>y for x,y in zip(row,row[1:]))
    return st[n]==(1,0),sum(len(row) for row in groups.values())

n=9
strings=[bits(x,n) for x in range(1<<n)]
assert len(set(strings))==1<<n
assert sum(3**sum(v)*F(offset(v),3**sum(v)) for v in strings)==F(n,4)*4**n
tested=ordered=mergers=0
for a,b in [(1,1),(1,3),(3,1),(9,1),(1,9),(5,7),(7,1),(11,13),(19,1),(55,1)]:
    assert gcd(a,b)==1
    for u in (-31,-6,-1,0,1,3,8,27):
        common=merged=before=row=0
        inv=pow(b,-1,2**n)
        for x,v in enumerate(strings):
            w=strings[((a*x+u)*inv)%(1<<n)]
            hit,cnt=localcheck(a,b,u,v,w)
            m=sum(p^q for p,q in zip(v,w))
            row+=F(5,4)**m*2**(sum(v)+sum(w))
            small=4**min(sum(v),sum(w))
            common+=small
            if hit:
                merged+=small
                if a==b:assert sum(v)==sum(w)
            else:
                before+=2**(sum(v)+sum(w))
            tested+=1
            ordered+=cnt
            mergers+=hit
        assert row==5**n
        assert 0<=common-merged<=before
assert ordered and mergers
print("affine input pairs:",tested)
print("changed two-bit blocks:",ordered)
print("absorbed pairs:",mergers)
print("all assertions passed")

