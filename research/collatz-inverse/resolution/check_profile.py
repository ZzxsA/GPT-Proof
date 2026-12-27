"""Exact tests of carry trits, the free ternary law and the profile mean."""
from fractions import Fraction as F
from random import Random

def offset(gaps):
    ans=F(0)
    for g in reversed(gaps):
        ans=(ans*3+1)/2**g
    return ans

def residue(x,m):
    return x.numerator*pow(x.denominator,-1,m)%m

rng=Random(92836412)
for _ in range(2000):
    n=rng.randint(1,35)
    g=[rng.randint(1,8) for _ in range(n)]
    x=offset(g)
    d=sum(g)
    c=residue(x,3**n)
    z=(x-c)/3**n
    i=rng.randint(1,100)
    v=c+3**n*i
    for a in g:
        v,r=divmod((v<<a)-1,3)
        assert r==0
    assert v==(i-z)*2**d
    assert v%3**7==2**d*(i-residue(z,3**7))%3**7
print('lift identities',2000)

# At level j, the first gap modulo 2*3^(j-1) has an exact geometric sum.
old=[F(1)]
for j in range(1,6):
    m=3**j
    period=2*3**(j-1)
    p=[F(0)]*m
    for g in range(1,period+1):
        h=F(2**(period-g),2**period-1)
        inv=pow(2,-g,m)
        for s,v in enumerate(old):
            p[inv*(1+3*s)%m]+=h*v
    assert sum(p)==1
    assert all(sum(p[i::m//3])==old[i] for i in range(m//3))
    assert m*p[-1]>=F(3,2)**j
    assert all(p[i]==0 for i in range(0,m,3))
    print('ternary depth',j,'maximum density %.8f'%float(m*max(p)))
    old=p

# Average over uniform z of the profile factor rho(U*(i-z)).
# The weights represent finite quadrature of the real integral.
for unit in (1,2,8,55):
    for i in range(-2,9):
        assert sum(m*p[unit*(i-z)%m] for z in range(m))==m

for lam in (F(1,4),F(2,3),F(6,5),F(8),F(23,4)):
    for d in (17,52,101):
        # Riemann sums via the offset and directly on the unfolded grid.
        lhs=sum((F(1,i)+F(0) for i in range(1,1+int(d*lam)) if d*lam/2<i),F(0))
        rhs=F(0)
        for q in range(d):
            for i in range(0,int(lam)+1):
                a=i+F(q,d)
                if lam/2<a<=lam:
                    rhs+=1/(a*d)
        assert lhs==rhs
print('discrete unfolding tests',15)
