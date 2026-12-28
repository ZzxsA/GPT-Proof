"""Exact checks of simultaneous stopping, alignment, and binary branches."""
from fractions import Fraction as F
from itertools import product
from math import gcd

def C(v):
    return sum(2**i*3**sum(v[i+1:]) for i,p in enumerate(v) if p)

def valuation(a):
    return (a&-a).bit_length()-1

def parity(x,n):
    v=[]
    for i in range(n):
        p=x%2
        v.append(p)
        x=(3**p*x+p)//2
    return tuple(v),x

def crossings(U):
    out={}
    for n in range(3,9):
        for w in product((0,1),repeat=n-1):
            v=(1,)+w
            j=sum(v)
            positions=[i for i,p in enumerate(v) if p][::-1]
            prefix=[F(3**(k+1),2**(n-i)) for k,i in enumerate(positions)]
            if max([1]+prefix[:-1])>U:continue
            assert prefix[-1]==F(3**j,2**n)
            assert sum(prefix)/3==F(C(v),2**n)
            x=(-C(v)*pow(3**j,-1,2**n))%(2**n)+2**n
            vv,z=parity(x,n)
            assert vv==v
            out.setdefault(j,[]).append((v,x,z,prefix[-1]))
    return out

def branch(A,B,h):
    for a,b,q in ((A,B,h),(B,A,-h)):
        k=valuation(b)
        if b!=2**k:continue
        for v in product((0,1),repeat=k):
            if 3**sum(v)==a and C(v)==q:return True
    return False

def check(U):
    counts=absorbed=reversed_order=0
    multiplicities={}
    for j,g in crossings(U).items():
        for first,second in product(g,repeat=2):
            if max(first[-1],second[-1])<=U:continue
            for A0,B0 in [(1,1),(1,2),(2,1),(3,2),(2,3),(5,4),(4,3),(1,3),(7,5),(1,4)]:
                A,B=A0,B0
                k1,k2=valuation(A),valuation(B)
                v,x,z,L=first
                w,y,q,K=second
                if len(v)-k1>len(w)-k2:
                    v,x,z,L,w,y,q,K=w,y,q,K,v,x,z,L
                    k1,k2,A,B=k2,k1,B,A
                    reversed_order+=1
                a,b=A>>k1,B>>k2
                h=B*q-A*z
                l=len(v)-k1
                d=len(w)-k2-l
                H=b*y-2**d*a*x
                assert H==(A*F(C(v),2**len(v))-B*F(C(w),2**len(w))+h)/(2**k2*K)
                v0=w[:d]
                assert parity((H*pow(b,-1,2**d))%2**d,d)[0]==v0
                r=sum(v0)
                u=(3**r*H+b*C(v0))//2**d
                assert 2**d*u==3**r*H+b*C(v0)
                assert (a*3**r*x+u)==b*parity(y,d)[1]
                assert u%gcd(a*3**r,b)==0
                i1=parity(x,l)[1]
                i2=parity(y,d+l)[1]
                v1,v2=v[l:],w[d+l:]
                assert b*3**sum(v2)*i2-a*3**sum(v1)*i1==h+a*C(v1)-b*C(v2)
                assert sum(w[d:d+l])-sum(v[:l])==sum(v1)-sum(v2)-r
                if b*3**sum(v2)==a*3**sum(v1) and i1==i2:
                    assert branch(A,B,h)
                    absorbed+=1
                key=(A,B,l,d,H,v)
                multiplicities.setdefault(key,set()).add((w,h))
                assert len(multiplicities[key])<=2**k2
                counts+=1
    return counts,absorbed,reversed_order
sums=[sum(v) for v in zip(*(check(U) for U in [F(6,5),2,3,5]))]
assert min(sums)>0
print("aligned pairs, mergers, reversed orientations:",*sums)
n=0
for k in range(9):
    for v in product((0,1),repeat=k):
        a,b,h=3**sum(v),2**k,C(v)
        x=(-h*pow(a,-1,b))%b+b
        bits,y=parity(x,k)
        assert bits==v and b*y-a*x==h
        assert branch(a,b,h) and branch(b,a,-h)
        n+=1
print("binary branches:",n)
print("all assertions passed")

