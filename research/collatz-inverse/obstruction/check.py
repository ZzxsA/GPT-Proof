"""Rational checks for the 391-prefix and 960-step obstruction."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
if not __debug__:raise SystemExit("Assertions required")

def show(t):
    # A decimal enclosure, by truncation downwards.
    scale=10**17
    x=t*scale//1
    return f"[{x}, {x+1}] * 10^-17"

# First count satisfying words, without reducing modulo three.
v=[1]
for i in range(1,392):
    v=[x+y for x,y in zip(v+[0],[0]+v)]
    for j in range(27*i//43+1):v[j]=0
p=F(sum(v),1<<391)
H=sum(F(1<<(i-1),3**(27*i//43+1)) for i in range(1,392))
assert H<241
assert p>F(313585,10**14)
assert all(3**(27*i//43+1)<<(391-i)>2**71 for i in range(392))
assert 27*391//43+1==246
print("Strict ballot probability",show(p))
print("Affine width in input units",show(H))
assert 2*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(4))>F(69,100)
assert F(2,3)*(F(69,100)-F(3,512))>F(45,100)
lifts=16*F(45,100)
for d in range(9):
    lifts+=min(sum((F(1,i+1) for i in range(2**d,2**(d+1)) if i%3!=r),F()) for r in range(3))
mass=p*lifts
print("Initial harmonic lower estimate",show(mass))
assert mass>F(326,10**10)

@lru_cache(None)
def walk(n,h):
    """P(max S_i >= h for i<=n), fair signs. Reflection."""
    return F(sum((1 if 2*k==n-h else 2)*comb(n,k)
                 for k in range((n-h)//2+1)),1<<n)

# Cross-check by direct first passage counting at all required lengths.
alive=[1]
for n in range(1,387):
    live=[x+y for x,y in zip(alive+[0],[0]+alive)]
    for i in range(n+1):
        if 2*i-n>=94:live[i]=0
    assert 1-F(sum(live),1<<n)==walk(n,94)
    alive=live
for h in range(160,451,2):
    assert walk(386,h)==sum((F(h*comb(n,(n-h)//2),n<<n)
                             for n in range(h,387,2)),F())

assert 3**808>2**1280
assert F(243,2)*(1+F(241,2**391))<122
early=sum((27*122*F(3**j,2**391)*walk(386,2*j-332) for j in range(246,392)),F())
late=0
for k in range(388,570,2):
    g=F(3**(166+k//2),2**(391+k))
    assert g<F(1,2**200)
    assert g*2**391>=max(2**(569-k),2**140)
    assert 241*g+F(1,2)<F(501,1000)
    assert (g+F(501,2000))/(1-F(501,1000*2**140))<F(26,100)
    late+=27*F(26,100)*walk(569-k,94)
print("Early loss upper estimate",show(early))
print("Late loss upper estimate",show(late))
print("Retained mass lower estimate",show(mass-early-late))
assert early<F(262,10**13) and late<F(197,10**13)
assert early+late<F(46,10**12)
assert early+late<F(15,10000)*mass
assert mass-early-late>F(325,10**10)
assert F(9704,10000)-15030000*F(325,10**10)<F(1,2)
print("All rational inequalities verified.")

