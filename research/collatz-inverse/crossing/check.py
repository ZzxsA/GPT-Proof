"""Exact arithmetic checks for asymptotic margins and finite recurrences.
Python 3 standard library. Numerical evidence is unnecessary for the theorems.
"""
from fractions import Fraction as F
from math import comb, isqrt
from functools import lru_cache
from itertools import product
from cmath import exp

def log_bounds(x):
    """For rational x>=1, bound ln x by 2*atanh((x-1)/(x+1))."""
    assert x>=1
    w=(x-1)/(x+1)
    n=40
    lo=sum(2*w**(2*j+1)/(2*j+1) for j in range(n))
    hi=lo+2*w**(2*n+1)/((2*n+1)*(1-w*w))
    return lo,hi

def root_floor(a,j,r,bits=20):
    """Lower dyadic bound with resolution 2^-bits for (a/j)^(1/r)."""
    assert 0<=a<=j
    lo,hi=0,1<<bits
    target=a<<(bits*r)
    while hi>lo+1:
        mid=(lo+hi)//2
        if mid**r*j<=target:lo=mid
        else:hi=mid
    return F(lo,1<<bits)

def check_margin(name,tlo,thi,kn,kd):
    qlo,qhi=1-thi,1-tlo
    l2,u2=log_bounds(F(2))
    l3,u3=log_bounds(F(3))
    hh=log_bounds(1/thi)[0]+qlo/thi*log_bounds(1/qhi)[0]
    # Round down/up to keep later integer calculations small.
    eps=10**8
    af=F((eps*(hh/u3-1))//1,eps)
    lf=F((eps*(u2/(tlo*l3)-1))//1+1,eps)
    assert l2>thi*u3
    n=1000
    # The integrand of (1.3) decreases. Use left endpoints.
    upper=F(0)
    for i in range(n):
        t=lf*i/n
        z=(t/(1+t))**kn
        upper+=1-root_floor(z.numerator,z.denominator,kd)
    upper*=lf/n
    assert af>upper
    print(f'{name} kappa={kn}/{kd}, rigorous rational comparison')
    print(' H/ln3 - 1 >=',af,' >=',float(af)-1e-9)
    print(' integral  <=',upper,' <=',float(upper)+1e-9)
    print(' margin >',float(af-upper)-1e-9)

check_margin('shortcut',F(1,4),F(1,4),5,4)
scale=10**10
r=isqrt(21*scale**2)
check_margin('unshortened', F(5*scale-r-1,2*scale), F(5*scale-r,2*scale),6,5)

def word_data(w):
    t=0
    P=0
    for i,g in enumerate(w):
        t+=g
        P=(P<<g)+3**i
    d=3**len(w)
    b=P*pow(2,-t,d)%d
    C=((b<<t)-P)//d
    assert (b<<t)-P==d*C
    return t,b,C

n=0
for i in range(4):
 for l in range(3):
  for j in range(4):
   for w in product((1,2,3),repeat=i+l+j):
    s,x,c=word_data(w[:i])
    t,y,r=word_data(w[i:i+l])
    u,z,v=word_data(w[i+l:])
    a,b,d=word_data(w)
    # Reveal prefix (b_i,S_i,[C_i]_{l+j}), buffer word, suffix pair.
    b2=(x+3**i*pow(2,-s,3**(l+j))*(y+3**l*pow(2,-t,3**j)*(z-r)-c))%(3**(i+l+j))
    assert b==b2 and a==s+t+u
    # Compute revealed constant via a dummy prefix with high carry zero,
    # and a dummy suffix with carry zero.
    P0=((x<<s)-3**i*(c%3**(l+j)))
    P1=((y<<t)-3**l*r)
    P2=(z<<u)
    P=((P0<<(t+u))+3**i*(P1<<u)+3**(i+l)*P2)
    revealed=((b<<a)-P)//3**(i+l+j)
    assert ((b<<a)-P)==3**(i+l+j)*revealed
    assert d==v+(c//3**(l+j)<<(t+u))+revealed
    n+=1
print(n,'exact three-part carry decompositions')

def point_counts(alpha,d,z):
    """Direct parity-word leaf counts by number of odd inversions."""
    out=[0]*(d+1)
    for n in range((d//(1+alpha))+1):
        from itertools import combinations
        for pos in combinations(range(1,d-alpha*n+1),n):
            hh=tuple(b-a for a,b in zip((0,)+pos,pos))
            _,b,_=word_data(hh)
            out[n]+=z%(3**n)==b
    return tuple(out)

def count_recurrence(alpha,d,z):
    if d==0: return (1,)
    res=list(count_recurrence(alpha,d-1,2*z)) + [0]
    if d>=1+alpha and z%3==2:
        for n,v in enumerate(count_recurrence(alpha,d-1-alpha,(2*z-1)//3)):
            res[n+1]+=v
    return tuple(res)

count_recurrence=lru_cache(None)(count_recurrence)
n=0
for alpha in (0,1):
 for d in range(9):
    c=3**(d//(1+alpha))
    sums=[0]*(d+1)
    for z in range(c):
        a=point_counts(alpha,d,z);b=count_recurrence(alpha,d,z)
        assert a==b
        for j,v in enumerate(a):sums[j]+=v
        n+=1
    for j in range(d+1):
        assert sums[j]*3**j==c*comb(d-alpha*j,j)
print(n,'exact leaf count vectors and mean binomial masses')

# Exact rational verification of the Duhamel expansion for a marked first shell.
def check_rec(alpha,p,h,D,z):
    q=1-p
    @lru_cache(None)
    def T(d,z,test):
        if d<0: return F(0)
        if d==0: return F(3*(z%3==2)-1 if test else 1)
        return q*T(d-1,2*z,test)+3*p*h*(z%3==2)*T(d-1-alpha,(2*z-1)//3,test)
    @lru_cache(None)
    def b(d):
        if d<0:return F(0)
        if d==0:return F(1)
        return q*b(d-1)+p*h*b(d-1-alpha)
    rhs=b(D)+p*h*sum(b(D-1-alpha-t)*T(t,z,1) for t in range(D-alpha))
    assert rhs==T(D,z,0)
n=0
for alpha in (0,1):
 for D in range(10):
  for z in range(21):
   for h in (F(1),F(-5,7)):
    check_rec(alpha,F(1,4),h,D,z)
    n+=1
print(n,'exact marked Duhamel identities')
