"""Reproducible checks of fixed-time identities and marked intervals."""
from fractions import Fraction as F
from math import gcd, log2
from random import Random

u = log2(3)
rng = Random(274977)

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

def run(x, t):
    z=[x]
    for _ in range(t):
        z.append(step(z[-1]))
    return z

def data(path):
    J=[0]
    for x in path[:-1]:
        J.append(J[-1]+x%2)
    return [j-u*v for j,v in enumerate(J)],J

def check_major(path):
    D,J=data(path)
    eta=1/16
    k=max(range(len(path)),key=lambda i:D[i]-eta*i)
    x,y=path[0],path[k]
    width=log2(x/y)
    if y<200 or width<20:
        return 0
    n=J[k]
    L=F(2**k,3**n)
    assert 0<=y-F(x,L)<10
    l=int(width/4)
    t=max(1,int(l/9))
    if J[l]<t+1:
        return 0
    odds=[i for i in range(k) if path[i]%2]
    a=odds[0]
    S=[k-i for i in reversed(odds)]
    p=n-t
    assert S[p-1]>=k-l and a<l
    assert S[-1]+a==k
    assert all(s-u*i>=(eta/2)*s for i,s in enumerate(S[p-1:],p))
    assert x==L*(y-sum(F(3**j,2**s) for j,s in enumerate(S)))
    w=rng.randrange(1,min(12,k))
    v=run(x%2**w,w)[-1]+3**J[w]*(x//2**w)
    assert v==path[w]
    return 1

count=0
for _ in range(6000):
    x=rng.randrange(2**149,2**150)
    count+=check_major(run(x,220))
assert count>3000
print('inverse truncations and binary progression changes',count)

count=last=0
for _ in range(12000):
    R=rng.randrange(50,7000)
    x=rng.randrange(R+1,20*R)
    path=[x]
    while path[-1]>R and len(path)<260:
        path.append(step(path[-1]))
    if path[-1]>R:
        continue
    D,J=data(path)
    t=len(path)-1
    k=max(range(t+1),key=lambda i:D[i]-.1*i)
    h=t-k
    z,y=path[k],path[-1]
    L=F(2**h,3**(J[t]-J[k]))
    assert 2*y>R>=y and L>=1
    assert L*y>=z and L*y-z<=L*h/3
    assert all(D[j]-D[k]<=.1*(j-k)+1.e-12 for j in range(k+1,t+1))
    assert all(D[k]-D[j]>=.1*(k-j)-1.e-12 for j in range(k))
    count+=1
    last+=h>0
print('first landings',count,'positive terminal stretches',last)

def factors(n):
    p=2
    while p*p<=n:
        while n%p==0:
            yield p
            n//=p
        p+=1
    if n>1:
        yield n

def phi(n):
    v=n
    for p in set(factors(n)):
        v=v//p*(p-1)
    return v

def mu(n):
    f=list(factors(n))
    return 0 if len(set(f))!=len(f) else (-1)**len(f)

ncheck=0
for Z in (16,48,100,150):
    for M in (1,5,6,35,77):
        D=[i for i in range(1,Z+1) if gcd(i,6*M)==1 and mu(i)]
        G=sum(F(1,phi(d)) for d in D)
        lam={d:d/G*sum(F(mu(j//d)*mu(j),phi(j)) for j in D if j%d==0) for d in D}
        assert lam[1]==1 and all(abs(lam[d])<=F(d,phi(d)) for d in D)
        assert sum(lam[d]*lam[e]*gcd(d,e)/(d*e) for d in D for e in D)==1/G
        assert G>=sum(F(1,i) for i in range(1,Z+1) if gcd(i,6*M)==1)
        ncheck+=1
print('rational upper-bound sieve identities',ncheck)

leaves=0
for n in (4,10,31,64,127,256):
    R=3**(20*n)
    S=[0]+[(3**i).bit_length()+2 for i in range(1,n+1)]
    mod=3**n
    residue=sum(3**(i-1)*pow(2,-S[i],mod) for i in range(1,n+1))%mod
    y=R-(R-residue)%mod
    assert 10*y>=9*R
    z=y
    seen=set()
    for i in range(1,n):
        z,r=divmod((z<<(S[i]-S[i-1]))-1,3)
        assert r==0 and 3*R<=z<=8*R and z%3
        g=next(g for g in range(10,16) if (z<<g)%9==4)
        v=((z<<g)-1)//3
        assert v%3 and v%2
        path=run(v,g+S[i])
        assert path[-1]==y and min(path[:-1])>R
        assert v not in seen
        seen.add(v)
        leaves+=1
print('branches with certified first landing',leaves)

# Check the optional last doubling in the uniform octave construction.
# Produce exact d by comparing X*3^j/v against powers of two.
count=0
for v in range(501,564,2):
    if v%3==0:
        continue
    for X in (18*v,32*v,56*v+1):
        seen=set()
        for j in range(2,9):
            d=(X*3**j//v).bit_length()
            assert 3**j*X < 2**d*v <= 2*3**j*X
            stack=[(v,0,0)]
            while stack:
                w,i,s=stack.pop()
                if i==j:
                    if s!=d:
                        continue
                    assert w%2==1 and X<2*w and w<2*X
                    a=int(w<X)
                    x=w<<a
                    assert x not in seen and X<=x<2*X
                    seen.add(x)
                    path=run(x,d+a)
                    assert path[-1]==v and min(path)>v//2
                    count+=1
                    continue
                if w%3:
                    for g in range(1,d-s-(j-i-1)+1):
                        x,r=divmod((w<<g)-1,3)
                        if r==0 and 2**(7*(s+g))>3**(8*(i+1)):
                            stack.append((x,i+1,s+g))
print('distinct octave extensions after optional doubling',count)
