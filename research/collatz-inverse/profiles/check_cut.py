"""Finite checks of cut offsets, shifts and the telescoping product."""
from math import log, log2
from fractions import Fraction as F
from random import Random

a,b = log(2), log(3)
rng=Random(657268)

def step(v):
    return (3*v+1)//2 if v%2 else v//2

def traject(v,n):
    path=[v]
    J=[0]
    C=[0.]
    for i in range(n):
        y=path[-1]
        J.append(J[-1]+y%2)
        C.append(C[-1]+(log(1+1/(3*y)) if y%2 else 0))
        path.append(step(y))
        assert abs(log(path[-1]) - (log(v)+b*J[-1]-(i+1)*a+C[-1]))<1e-10
    return path,J,C

def address(path,k):
    Y=F(0)
    n=0
    j=0
    for d in range(1,k+1):
        if path[k-d]%2:
            n+=1
            Y+=F(3**(n-1), 2**d)
            j=d
    return n,Y,k-j

def check(path,J,C,eta,u):
    v,y0=path[0],path[u]
    k=max(range(u+1),key=lambda j:(1-eta)*j-J[j]*b/a)
    y=path[k]
    n,Y,tail=address(path,k)
    assert (y-Y)*2**k==3**n*v
    assert J[k]==n
    assert abs(C[k]+log(float(1-Y/y)))<1e-10
    assert k-tail>=0
    for i in range(k):
        assert (k-i)*(1-eta)>(J[k]-J[i])*b/a
    for i in range(k+1,u+1):
        assert (i-k)*(1-eta)<(J[i]-J[k])*b/a
    # Replace each infinite correction by the exact one through a common endpoint.
    for h in (0,k//2,k,u):
        w=path[h]
        delta=(-log(y)+C[k])-(-log(w)-(C[u]-C[h])+(k-h)*a+C[u])
        assert abs(delta/b-round(delta/b))<1e-8
    return n

totals=[0,0]
for _ in range(8000):
    x=rng.randrange(1,1<<rng.randrange(2,67))
    path,J,C=traject(x,rng.randrange(10,131))
    u=path.index(min(path))
    totals[0]+=check(path,J,C,1/8,u)
    totals[1]+=check(path,J,C,1e-5,len(path)-1)
print('cuts', 16000, 'tested gaps at two discounts', *totals)

for p in range(1,12000,2):
    z=step(p)
    j=next(g for g in range(12,18) if (2**g*z)%9==4)
    v=(2**j*z-1)//3
    assert v%2 and v%3
    y=v
    for _ in range(j):
        y=step(y)
    assert y==z
    assert log(1+1/(3*v))+8/v<log(1+1/(3*p))/8
print('side branches',6000)

