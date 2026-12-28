"""Check the continuum of local entropy estimates and the deadline table.

All endpoints are rational. Arithmetic except in the last, optional display
is done with integers rounded outwards on a fixed grid or exact fractions.
Python 3.10+. Do not disable assertions.
"""
from fractions import Fraction as F
from math import factorial

assert __debug__
S = 10**20


def _pair(l, r):
    assert type(l) is int and type(r) is int and l <= r
    a = I.__new__(I)
    a.l, a.r = l, r
    return a


class I:
    """Closed interval [l/S,r/S]."""

    __slots__ = ("l", "r")

    def __init__(self, x, y=None):
        if isinstance(x, I):
            assert y is None
            self.l, self.r = x.l, x.r
            return
        assert not isinstance(x, float) and not isinstance(y, float)
        self.l = (S * F(x)) // 1
        self.r = -((-S * F(x if y is None else y)) // 1)
        assert self.l <= self.r

    def __add__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        y = I(y)
        return _pair(self.l+y.l, self.r+y.r)

    __radd__ = __add__

    def __neg__(self):
        return _pair(-self.r, -self.l)

    def __sub__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        return self + (-I(y))

    def __rsub__(self, y):
        return -self+y

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        a, b = self.l, self.r
        o = I(other)
        c, d = o.l, o.r
        w = (a*c, a*d, b*c, b*d)
        return _pair(min(w)//S, -((-max(w))//S))

    __rmul__ = __mul__

    def inv(self):
        assert self.l > 0
        return _pair(S*S//self.r, -((-S*S)//self.l))

    def __truediv__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        return self * I(y).inv()

    def __rtruediv__(self, y):
        return self.inv()*y

    def maximum(self, y):
        y = I(y)
        return _pair(max(self.l, y.l), max(self.r, y.r))

    def __lt__(self, y):
        return self.r < I(y).l

    def __gt__(self, y):
        return self.l > I(y).r

    def __repr__(self):
        return f"[{self.l}, {self.r}]/10^20"


class Jet:
    """Enclosures of a value and its first derivative."""

    __slots__ = ("v", "d")

    def __init__(self, val, der=0):
        if isinstance(val, Jet):
            self.v, self.d = val.v, val.d
        else:
            self.v, self.d = I(val), I(der)

    def __add__(self, y):
        y = Jet(y)
        return Jet(self.v+y.v, self.d+y.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, other):
        return self + (-Jet(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, y):
        y = Jet(y)
        return Jet(self.v*y.v, self.d*y.v+self.v*y.d)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = Jet(y)
        q = self.v/y.v
        return Jet(q, (self.d-q*y.d)/y.v)

    def maximum(self, y):
        y = Jet(y)
        if self.v < y.v:
            return y
        if y.v < self.v:
            return self
        return Jet(self.v.maximum(y.v), _pair(min(self.d.l, y.d.l), max(self.d.r, y.d.r)))


def ln_small(x):
    assert F(1) <= x <= F(3)
    w = (x-1)/(x+1)
    t = sum(2*w**(2*j+1)/(2*j+1) for j in range(44))
    return I(t, t+2*w**89/(89*(1-w*w)))


ln2 = ln_small(F(2))
u = ln_small(F(3))/ln2
v = 1-u/2
c = v/u
ell = I("3.68")
k = ln2/ell
horizon = I("1.535")


def horner(x, coeffs):
    y = Jet(0)
    for a in reversed(coeffs):
        y = y*x+a
    return y


ODD = [I(F(1, factorial(2*j+1))) for j in range(12)]
EVEN = [I(F(1, factorial(2*j+2))) for j in range(12)]
LOG = [I(F((-1)**j, j+1)) for j in range(16)]


def functions(x):
    # Return ln(cosh x)/x^2 and tanh(x)/x, continued at zero.
    # In w=x^2<=1/4, the factorial series tails and their w derivatives
    # starting at j=12 are bounded by 10^-20. For |y|<=1/8, the absolute
    # tail after y^15 of log(1+y)/y is at most (1/8)^16/(1-1/8).
    # Its derivative has absolute tail at most (1/8)^15/(1-1/8).
    w = x*x
    assert I("-.25") < w.v < I(".25")
    tiny = _pair(-1, 1)
    coshm = horner(w, EVEN) + Jet(tiny, w.d*tiny)
    y = w*coshm
    assert I("-.125") < y.v < I(".125")
    logs = horner(y, LOG)+Jet(I("-5e-15", "5e-15"), y.d*I("-4e-14", "4e-14"))
    sinhm = horner(w, ODD)+Jet(tiny, w.d*tiny)
    return coshm*logs, sinhm/(1+y)


# All tangents are normalized by z. The three are quadratics.
TANGENTS = [
    (912328, -132308, 55830),
    (674183, -70107, 55530),
    (836951, 68874, -17471),
]


def accounting(z):
    f, ratio = functions(z*k)
    T = k*ratio
    A0, B0 = I(".79771")*T, I(".98304")*T
    a, b = A0/(1+z*A0), B0/(1+z*B0)
    a1, b1 = 1-z*a, 1-z*b
    d = k*k*f/ln2-2*c/ell
    g1, g2, g3 = (horner(z, t)/1000000 for t in TANGENTS)
    gp = (a1*g1).maximum(I(".75557")+I(".0181")*z*z)
    theta = v*(1-z)

    def score(g):
        return ln2*g*g*functions(ln2*z*g/2)[0]/4 - c*g

    P = theta*score(gp)+(1-theta)*(a1*score(g1)+d)
    Q = b1*score(g3)
    D = (P-Q)/(2-theta)
    rate = -Q-D
    R = b1*g2-2/ell
    X = u*(a+z*d)+2/ell-a1*g1+R-z*u*D
    Y = 2/ell-b1*g3+u*(b+z*D)
    J = b1*(score(g2)-score(g3))
    return R, X, Y, J, rate-(I(".06521")+I(".0025")*(1-z))


def local_proof():
    assert 0 < v < ".208"
    assert k*functions(Jet(k))[1].v < ".186159"
    # Raw entropy bound for the output length.
    g0, Q = 4*c/ln2, 2/ln2
    eps = 2*(I(".06522")-Q*c*c)
    b0 = (eps/g0 + g0/(2*Q))/2
    b1 = I(".0025")/g0
    assert b0+b1 < ".09"
    assert u*b0 < ".14" and u*b1 < I('.93')*v

    def certify(a, b, depth):
        m = (a+b)/2
        whole, mid = accounting(Jet(I(a, b), 1)), accounting(Jet(m))
        width = I(a-m, b-m)
        R, X, Y, J, gap = [t.v+w.d*width for t, w in zip(mid, whole)]
        loss = X.maximum(Y).maximum(0)*I(".045") + J.maximum(0)
        if R > 0 and gap > loss:
            return 1, depth
        assert depth < 18, (a, b, R, X, Y, J, gap)
        n, d1 = certify(a, m, depth+1)
        k0, d2 = certify(m, b, depth+1)
        return n+k0, max(d1, d2)

    leaves, largest = certify(F(0), F(1), 0)
    print("Local rate certified on", leaves, "intervals, maximum depth", largest)


def free_intercept():
    t, Q = 2*c, 2/ln2
    t2 = t*t
    upper = (2*t/ln2)*(1+t2/3+t2*t2/(5*(1-t2)))
    assert upper < ".774"
    assert (I(".06522")-Q*c*c)/(4*c/ln2)+upper/(4*Q) < ".088"
    R, X, Y, _, _ = (g.v for g in accounting(Jet(1)))
    A0 = I(".79771")*functions(Jet(k))[1].v*k
    loss = A0/(1+A0)+(2/ell+R+X.maximum(Y).maximum(0)-X)/u
    assert loss < ".48109"
    a, b, power = F(".93479"), F(".48109"), F(1)
    assert F(".30")*b > 2*(1-a)
    for j in range(9):
        assert power > a
        power = (a+b)*power/(power+b)
    assert power < F(".9348")
    print("Intercept coefficient below .48109 and ninth exponent below .9348")


TABLE = [
    ("7", ".00125"), ("7.1", ".0038"), ("7.5", ".013"),
    ("8", ".023"), ("9", ".038"), ("10", ".0485"),
    ("11", ".055"), ("12", ".0598"), ("13", "1/16"),
    ("14", ".0642"), ("15", ".065"), ("15.5", ".06517"),
    ("16", ".065205"),
]


def deadline(clock, gamma):
    L = I(clock)*ln2
    assert L*v > 1
    # Enclose the time inequality and its derivative.
    def margin(z):
        theta = (1-z)*v
        d = (I(".06521")+I(".0025")*(1-z))*z*z
        return (1-horizon*theta)*d - I(gamma)*(1-L*theta)

    def visit(a, b, depth):
        m = (a+b)/2
        value = margin(Jet(m)).v
        deriv = margin(Jet(I(a, b), 1)).d
        if value+deriv*I(a-m, b-m) > 0:
            return 1
        assert depth < 20, (clock, gamma, a, b)
        return visit(a, m, depth+1)+visit(m, b, depth+1)

    n = visit(F(0), F(1), 0)
    print("C =", clock, "gamma =", gamma, "certified on", n, "intervals")


if __name__ == "__main__":
    local_proof()
    free_intercept()
    for row in TABLE:
        deadline(*row)

