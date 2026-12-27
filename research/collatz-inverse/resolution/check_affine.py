"""Exact affine averaging on finite ternary quotients."""
from fractions import Fraction as F
from random import Random
rng=Random(2652381)
trials=0
for m in range(1,5):
    n=3**m
    units=[u for u in range(n) if u%3]
    for _ in range(5):
        f=[rng.randrange(-8,10) for z in range(n)]
        c={i:rng.randrange(-3,5) for i in range(-5,9)}
        t=[sum(a*f[(u*i+v)%n] for i,a in c.items()) for u in units for v in range(n)]
        mean=F(sum(f),n)*sum(c.values())
        assert F(sum(t),len(t))==mean
        variance=F(sum(y*y for y in t),len(t))-mean**2
        witness=F(0)
        old_energy=F(sum(f),n)**2
        old_b=sum(c.values())**2
        for j in range(1,m+1):
            d=3**j
            energy=sum(F(sum(f[a::d]),n//d)**2 for a in range(d))/d
            b=sum(sum(v for i,v in c.items() if (i-a)%d==0)**2 for a in range(d))
            weight=F(3*b-old_b,2)
            assert weight>=0
            witness+=weight*(energy-old_energy)
            old_b,old_energy=b,energy
        assert variance==witness
        trials+=1
print("exact variance comparisons",trials)

# At each dilation branch, (c, U', Z') is uniform on the product
# of one trit, the units and the translations of the smaller quotient.
for m in range(1,5):
    n=3**m
    for g in (1,2,3,4,7,12):
        counts={}
        for u in range(3*n):
            if u%3==0:continue
            b=pow((1<<g)*u,-1,3*n)
            for z in range(3*n):
                r=(z+b)%(3*n)
                v=(r%3,(u<<g)%n,r//3)
                counts[v]=1+counts.get(v,0)
                for j in (-7,0,9):
                    x=3*j+r%3
                    assert (((u<<g)*(x-z)-1)//3-v[1]*(j-v[2]))%n==0
        assert len(counts)==2*n*n and set(counts.values())=={3}
print("dilation and affine branch tests",24)
