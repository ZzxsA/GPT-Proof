"""Test projected lattices and exact periodizations of the shortest samplings."""
from fractions import Fraction as F
from itertools import combinations
from math import log2, gcd, factorial, comb

u=log2(3)
def verify(a,b):
    k1,n1=next((k,n) for k in range(-12,13) for n in range(-12,13) if a*k+b*n==1)
    delta=1-u/2
    D=123.4567
    N=0
    for k in range(2,63):
        for n in range(k+1):
            h=a*k+b*n
            # The sign of the primitive step is allowed to vary.
            j=n1*k-k1*n
            assert (k,n)==(h*k1+j*b,h*n1-j*a)
            v=k-u*n-D
            assert abs(v-((k1-u*n1)*h-D+(a*u+b)*j))<1.e-10
            assert abs(delta*h-((a+b/2)*(D+v)+(a*u+b)*(2*n-k)/2))<1.e-10
            N+=1
    return N
print('projected sites',sum(verify(a,b) for a in range(-5,6)
                             for b in range(-5,6) if gcd(a,b)==1))

def tents(t,periods,order=0):
    n=len(periods)
    e=n-1-order
    a=F(0)
    for s in range(n+1):
        for cp in combinations(periods,s):
            x=t-sum(cp)
            if x>0:
                a+=(-1)**s*x**e
    for p in periods:
        a/=p
    return a/factorial(e)

count=0
for u0 in (F(19,12),F(84,53),F(485,306)):
    for P in ((F(1),u0),(u0,u0+1),(F(1),u0,u0+1)):
        for t in (F(i,101) for i in range(1,101)):
            for p in P:
                grid=[t+j*p for j in range(8)]
                assert sum(tents(x,P) for x in grid)==1/p
                if len(P)==3:
                    assert sum(tents(x,P,2) for x in grid)==0
                    assert min(tents(x,P)+tents(x,P,2)/200 for x in grid)>=0
                count+=1
print('exact periodizations at rational test lengths',count)

# The finite shift ratio behind the local clock kernel.
for k in range(1,81):
    for n in range(1,k+1):
        assert sum(comb(k-e-1,n-1) for e in range(k-n+1))==comb(k,n)
print('finite trailing-zero sums',80*81//2)
