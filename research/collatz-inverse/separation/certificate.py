"""Reconstruct and verify a positive supersolution. Only exact integers/rationals."""
from fractions import Fraction as F
from math import floor, ceil
from functools import lru_cache

R=64
GRID=64
D=4
SCALE=10**12
BOTTOM=SCALE//10**4

def logbounds(x):
    z=(F(x)-1)/(F(x)+1)
    assert 0<=z<1
    y=2*sum(z**(2*i+1)/(2*i+1) for i in range(40))
    return y,y+2*z**81/(81*(1-z*z))

ll2,ul2=logbounds(2)
ll3,ul3=logbounds(3)
lo=F(630929753571457,10**15)
hi=lo+F(1,10**15)
assert lo<ll2/ul3<ul2/ll3<hi

@lru_cache(None)
def root_up(x,power=5):
    """ceil(SCALE*x**(1/power)) with an integer certificate."""
    x=F(x)
    n,d=x.numerator*SCALE**power,x.denominator
    a,b=0,2*SCALE
    assert 0<n<=d*b**power
    while b>a+1:
        m=(a+b)//2
        if d*m**power>=n: b=m
        else: a=m
    assert d*(b-1)**power<n<=d*b**power
    return b

matched=(root_up((1-lo)**5/16),root_up(hi**5*F(81,16)))
cross=(root_up((hi*(1-lo))**5/256,10),
       root_up((hi*(1-lo))**5*F(81,16)**2,10))
# Each row after removing beta^|delta| from both sides has these two coefficients.
# Negative and tied exterior constants. At d=0 both signs use the tie value.
C=(F(83,100),F(69,100),F(592,1000),F(53,100),F(1,2))
def const(z,d):
    return C[min(d,D)] if d==0 or z<0 else F(1)

assert hi*(1-lo)<F(483,1000)**2
assert 2*(1-hi)*65>hi*68
assert 2*(1-hi)>hi
assert F(483,1000)*(1+C[1])<=C[0]
for d in range(1,6):
    minus,plus=C[min(4,d-1)],C[min(4,d+1)]
    assert F(483,1000)*(minus+plus)<=C[min(d,4)]
    assert 5*65*plus>203*minus and 5*plus>3*minus
assert (1-lo)*root_up(F(1,16))<F(1,4)*SCALE

def exterior(z,k):
    assert z>=R
    return root_up(k**5/(2+F(z))**4)

cells=[(0,t) for t in range(1,R+1)]
for d in range(1,D):
    cells+=[(d,t) for t in range(-R*3**d,R*3**d+1)]
cells+=[(D,i) for i in range(-R*GRID,R*GRID+1)]
index={v:i for i,v in enumerate(cells)}
N=len(cells)
assert len(index)==N==13252
# The value at index N is the positive reward on absorption. Later indices
# store outward bounds on exterior values and are never updated.
fixed=[BOTTOM]
rows=[]
skin=[]

def outside(z,k):
    fixed.append(exterior(z,k))
    return (N+len(fixed)-1,)

def point(d,t):
    if d==0:
        if t==0:return (N,)
        t=abs(t)
    z=F(t,3**d)
    if abs(z)>R:return outside(abs(z),const(z,d))
    if d<D:return (index[d,t],)
    assert d==D
    return interval(z,z)

def interval(l,h,allow_three=False):
    """All possible targets on the real interval, overestimating at endpoints."""
    assert isinstance(l,F) and isinstance(h,F) and l<=h
    a=max(-R*GRID,ceil(GRID*l-F(1,2)))
    b=min( R*GRID,floor(GRID*h+F(1,2)))
    ids=[index[D,i] for i in range(a,b+1)]
    if allow_three:
        a=max(-27*R,ceil(l*27))
        b=min( 27*R,floor(h*27))
        ids.extend(index[3,t] for t in range(a,b+1))
    if l< -R:ids.extend(outside(max(R,-h), C[3] if allow_three else C[4]))
    if h> R:ids.extend(outside(max(R, l),F(1)))
    assert ids
    return tuple(ids)

def row(i,coef,u,v):
    rows.append((i,coef[0],coef[1],u,v))

for i,(d,t) in enumerate(cells):
    if d<D:
        z=abs(F(t,3**d))
        if z>=31:skin.append((i,z,const(t,d)))
        if t%2==0:
            row(i,matched,point(d,t//2),point(d,(3*t+1-3**d)//2))
        elif d==0:
            row(i,(cross[0],cross[0]),point(1,(3*t+1)//2),point(1,(1-3*t)//2))
        else:
            row(i,cross,point(d+1,(3*t+1)//2),point(d-1,(t-3**(d-1))//2))
    else:
        l=max(F(-R),F(2*t-1,2*GRID))
        h=min(F( R),F(2*t+1,2*GRID))
        z=max(abs(l),abs(h))
        if z>=31:skin.append((i,z,const(t,d)))
        a,b=(3*l-1)/2,(3*h-1)/2
        row(i,matched,interval(l/2,h/2),interval(a,b+F(1,162)))
        row(i,cross,interval(l/2,h/2+F(1,486)),interval(a,b,True))

assert len(rows)==21445
assert set(i for i,*_ in rows)==set(range(N))

def reconstruct():
    """Inflated iterations are only a way to find the vector."""
    single=[(i,a,b,u[0],v[0]) for i,a,b,u,v in rows if len(u)==len(v)==1]
    multi=[(i,a,b,u,v) for i,a,b,u,v in rows if len(u)>1 or len(v)>1]
    f=[BOTTOM]*N+fixed
    for _ in range(320):
        g=[0]*N
        for i,a,b,u,v in single:
            x=a*f[u]+b*f[v]
            if x>g[i]:g[i]=x
        take=f.__getitem__
        for i,a,b,u,v in multi:
            x=a*max(map(take,u))+b*max(map(take,v))
            if x>g[i]:g[i]=x
        f=[max(BOTTOM,(x*20001)//(SCALE*20000)) for x in g]+fixed
    return f[:N]

def verify(f):
    assert len(f)==N and min(f)>=BOTTOM and max(f)<=SCALE
    f=f+fixed
    slack=SCALE**2
    for i,a,b,u,v in rows:
        lhs=a*max(f[j] for j in u)+b*max(f[j] for j in v)
        rhs=f[i]*SCALE
        assert lhs<rhs
        slack=min(slack,rhs-lhs)
    for i,z,k in skin:
        # f_i / SCALE <= k*(2+z)^(-4/5), checked without rounding
        assert f[i]**5*(2+z)**4<=(SCALE*k)**5
    print("states",N,"rows",len(rows),"boundary cells",len(skin))
    print("coefficient ceilings per 10^12",matched,cross)
    print("minimum positive row slack per 10^24",slack)

if __name__=="__main__":
    verify(reconstruct())

