"""Exact outward enclosures of the numerical estimates. Python 3.9+."""
from fractions import Fraction as F
from math import isqrt

SCALE = 10**26

def floor_grid(x):
    return F((x * SCALE) // 1, SCALE)

def ceil_grid(x):
    return -floor_grid(-x)

class Ball:
    def __init__(self, x, y=None):
        if isinstance(x, Ball):
            self.l, self.r = x.l, x.r
            return
        assert not isinstance(x, float) and not isinstance(y, float)
        self.l = floor_grid(F(x))
        self.r = ceil_grid(F(x if y is None else y))
        assert self.l <= self.r

    def __add__(self, other):
        b = Ball(other)
        return Ball(self.l + b.l, self.r + b.r)
    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.r, -self.l)

    def __sub__(self, other):
        return self + (-Ball(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = Ball(other)
        t = [x*y for x in (self.l, self.r) for y in (b.l, b.r)]
        return Ball(min(t), max(t))
    __rmul__ = __mul__

    def inv(self):
        assert self.l * self.r > 0
        return Ball(1/self.r, 1/self.l)

    def __truediv__(self, other):
        return self * Ball(other).inv()

    def __rtruediv__(self, other):
        return other * self.inv()

    def __lt__(self, other):
        return self.r < Ball(other).l

    def __gt__(self, other):
        return self.l > Ball(other).r

    def show(self):
        # Decimal interval for display only.
        lo, hi = self.l * 10**12 // 1, -(-self.r * 10**12 // 1)
        return '[%d, %d] x 10^(-12)' % (lo, hi)

def log12(x):
    # For 1 <= x <= 2 use log x = 2 atanh((x-1)/(x+1)).
    assert 1 <= x <= 2
    v = (x-1)/(x+1)
    term, part = v, F(0)
    for i in range(40):
        part += 2*term/(2*i+1)
        term *= v*v
    return Ball(part, part + 2*term/((2*i+3)*(1-v*v)))

LN2 = log12(F(2))

def logpoint(x):
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**e:
        e -= 1
    return e*LN2 + log12(x / F(2)**e)

def ln(x):
    b = Ball(x)
    return Ball(logpoint(b.l).l, logpoint(b.r).r)

def log(x):
    return ln(x)/LN2

def sqrt2(k):
    assert k in (2, 4)
    d = isqrt(2*SCALE**k)
    if k == 4:
        d = isqrt(d)
    assert d**k <= 2*SCALE**k < (d+1)**k
    return Ball(F(d, SCALE), F(d+1, SCALE))

u = log(3)
alpha = 1/u
h = -alpha*log(alpha)-(1-alpha)*log(1-alpha)
g, Q, p = log(alpha/(1-alpha)), 2/LN2, 2*alpha-1
a1, a2, L = Ball('.52'), Ball('.66'), Ball(4)
assert 0 < a1 < L/2 and 0 < a2 < L/2
r = sqrt2(2)
rho = (r-1)/(r+1)
assert rho*rho < a1*a2/((L-a1)*(L-a2))
f = sqrt2(4)
t = 4*log((f+1/f)/2)
bx, by = a1*(u+g)-a2*g, 2+a2*(u+g)-L*g
c, cz = bx-by, 2*by-a2*u
Q1, Q2 = (L-a1)*Q, (L-a2)*Q
assert 0 < c < a1*g and cz < 0 and c < a1*u
ds = (p-t-(a1+a2)*(1-h)-c*c/(4*Q1)-by*by/(4*Q2))/L
a, b0, b = Ball('.93628'), Ball('.555'), Ball('.603')
assert ds > '.02736' and h-ds/2 < a
loss = [(2*a1-c/u)/L, -cz/(L*u), 2/(L*u)]
limits = [Ball(x) for x in ('.2201','.0192','.3155')]
assert all(0 < x < y for x, y in zip(loss, limits))
assert sum(limits) < b0
assert sum(i*y for i, y in enumerate(limits, 1)) < 2*b
assert 2*a + limits[2]*Ball('.41') > 2
assert u < '1.59'
for name, value in zip(['u','h','t','d*','h-d*/2','loss1','loss2','loss3'],
                       [u,h,t,ds,h-ds/2,*loss]):
    print(name, value.show())
lam = Ball(1)
for _ in range(9):
    lam = (a+b0)*lam/(lam+b0)
    assert lam > a
assert lam < '.93629'
print('lambda_9', lam.show())
# Parameters for the adaptive split. Enclose 2^(10/39) on the same grid.
lo, hi = SCALE, 2*SCALE
target = 2**10 * SCALE**39
while hi-lo>1:
    mid = (lo+hi)//2
    if mid**39<=target:
        lo = mid
    else:
        hi = mid
assert lo**39 <= target < hi**39
L, a1, a2 = Ball('3.9'), Ball('.52'), Ball('.6532')
x = Ball(F(lo,SCALE),F(hi,SCALE))
t = L*log((x+1/x)/2)
rho = (x*x-1)/(x*x+1)
assert 0<a1<L/2 and 0<a2<L/2
assert rho*rho < a1*a2/((L-a1)*(L-a2))
R0 = p-t
K = R0-(a1+a2)*(1-h)
Q1,Q2 = (L-a1)*Q, (L-a2)*Q
bx,by = a1*(u+g)-a2*g, 2+a2*(u+g)-L*g
T = u/2*(R0-(a1-a2)*(1-h))
c,f,cz=bx-by-(a1-a2)*(1-h)*u, by-T, 2*by-a2*u-T
chat, fhat = Ball('.2125'), Ball('.379')
C1,C2 = chat*chat/(4*Q1), fhat*fhat/(4*Q2)
Lx,Lv,Lz = c-chat+u*(C2-C1), f-fhat-u/2*(C2-C1), cz-u/2*(C2-C1)
assert Lx<0 and Lv<0 and Lz<0
a, b0, b = Ball('.93589'), Ball('.479'), Ball('.600')
ds = (K-C1-C2)/L
assert ds > '.02814' and h-ds/2<a and h-Ball('.0282')/2<a
assert 1+u/4*(Ball('.0282')/g+g/(2*Q)) < '1.07'
assert Ball('1.07')/(1-Ball('.12')) < '1.22'
assert a+b0*Ball('.35')/2 > 1 and a+b*Ball('.12') > 1
loss=[(a1-Lx/u)/L, -Lz/u/L, 2/u/L]
limits=[Ball(v) for v in ('.1334','.0216','.3236')]
assert all(0<x<y for x,y in zip(loss,limits))
assert sum(limits)<b0
assert sum(x*Ball(w) for x,w in zip(limits,('1.22','2','3.07')))<2*b
lam=Ball(1)
for i in range(9):
    lam=(a+b0)*lam/(lam+b0)
    assert lam>a
assert lam<'.9359'
for name, value in zip(['d','h-d/2','loss1','loss2','loss3','lambda_9'],
                       [ds,h-ds/2,*loss,lam]):
    print('adaptive',name,value.show())
delta = Ball('.064105')
assert a+delta < 1 and delta/b < 1-u/2
assert Ball('.20750') < 1-u/2
assert u*u*LN2 < 2*Ball('.934')*Ball('.934')
assert delta/b < '.20750'
# Reciprocals f(t)=1/max(A-B*sqrt(gamma*t),(delta-gamma*t)/b)
# are evaluated on the fixed grid 1/S by integer division with directed rounding.
S = 10**18
A,B,D,b0 = (int(F(s)*S) for s in ('.20750','.934','.064105','.600'))
assert all(F(i,S)==F(s) for i,s in zip((A,B,D,b0),('.20750','.934','.064105','.600')))

def enclose_cost(g, num, den):
    # g = gamma * S, num/den is in [0,1].
    z = g*num
    root = isqrt((z*S)//den)
    slope1_lo = A-(B*(root+1)+S-1)//S
    slope1_hi = A-B*root//S
    slope2_lo = ((D*den-z)*S)//(b0*den)
    sl,sh = max(slope1_lo,slope2_lo),max(slope1_hi,slope2_lo+1)
    assert 0<sl<=sh
    return S*S//sh, (S*S+sl-1)//sl

n=65536
for gg,tt,C in [
        ('.007','.10264',8), ('.014','.16605',9),
        ('.02','.21547',10), ('.025','.25384',11),
        ('.03','.28379',12), ('.038','.31938',14),
        ('.042','.33414',15), ('.045','.34489',16),
        ('.05','.36402',18), ('.055','.39150',21),
        ('.06','.50529',26), ('.0625','.60531',33),
        ('.063','.63731',37), ('.0635','.68156',42),
        ('.0637','.70673',46), ('.064','.77204',59),
        ('.0641','.85405',93)]:
    gamma,t = F(gg),F(tt)
    assert 0<gamma<F(D,S) and 0<t<1
    g=int(gamma*S)
    assert F(g,S)==gamma
    num,den=t.numerator,t.denominator
    f0,f1=enclose_cost(g,num,den)
    grid_upper=sum(enclose_cost(g,num*n,num*n+(den-num)*i)[1] for i in range(n))
    I=(1-t)*F(grid_upper,n*S)
    right=F('1.535')+(I-(1-t)*F(f0,S))/t
    upper=max(F(f1,S),right)/LN2.l
    assert upper<C
    print('gamma',gg,'upper bound on clock coefficient',Ball(upper).show(),'<',C)
print('All rational estimates passed.')

