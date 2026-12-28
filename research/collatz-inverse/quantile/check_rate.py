"""Check weight identities, rate derivatives and the deadline expansion.

The logarithmic numerical checks use decimal arithmetic as diagnostics.
The weight ratios and series coefficient checks use exact rational arithmetic.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

assert __debug__
getcontext().prec = 70
lam = D(2).ln()
b = D(3).ln()
mu = lam-b/2
sigma2 = b*b/(4*mu**3)


def weight():
    checked = 0
    for p in (F(1, 3), F(2, 5), F(1, 2), F(5, 9), F(3, 4)):
        for k in range(32):
            for n in range(k+1):
                for v in range(k-n+1):
                    d = k-v
                    lhs = F(3**n, 2**k)
                    wp = 3**n*p**n*(1-p)**(d-n)
                    exponential = (2*(1-p))**(-k)*(p/(1-p))**(-n)
                    assert (1-p)**v * exponential * wp == lhs
                    checked += 1
    print("Exact reweightings:", checked)


def rate(M, t):
    p = (lam-M/t)/b
    return t*(lam+p*p.ln()+(1-p)*(1-p).ln())


def derivatives():
    delta = D('1e-21')
    for M in map(D, (10, 30, 1250)):
        for shift in map(D, (-1, 0, 1)):
            t = M/mu+shift*M.sqrt()
            p = (lam-M/t)/b
            beta = -(p/(1-p)).ln()/b
            alpha = (2*(1-p)).ln()-beta*lam
            assert abs(alpha*t+beta*M-rate(M, t)) < D('1e-58')
            da = (rate(M, t+delta)-rate(M, t-delta))/(2*delta)
            db = (rate(M+delta, t)-rate(M-delta, t))/(2*delta)
            assert max(abs(alpha-da), abs(beta-db)) < D('1e-36')
    print("Rate identity and nine pairs of derivative checks passed")


def poly(*xs):
    ans = [F(1)]+[F(0)]*4
    for x in xs:
        ans = [sum(ans[i-j]*x[j] for j in range(min(len(x), i+1)))
               for i in range(5)]
    return ans


def series():
    # Write g=2*mu^2/(3*b^2). Check the cancellation as a polynomial
    # of degree <=1 in g by substitution at two distinct values.
    for g in (F(0), F(1)):
        x = [F(0), F(1), F(1, 2), F(1, 8)-g/2]
        u, v, w = poly(x, x), poly(x, x, x), poly(x, x, x, x)
        assert [u[i]-v[i]+(1+g)*w[i] for i in range(5)] == [0, 0, 1, 0, 0]
    # 0 < mu < b/2 follows from 3 < 4 and 2 < 3, proving positivity.
    assert F(1, 8)-F(1, 4)/3 > 0
    print("Cubic inverse series and positive cubic sign verified")


def sharpness():
    # Numerical illustrations only, with r=M^(7/10).
    gamma = D('0.0652')
    for j in [2, 3, 4, 5]:
        M, r = D(10)**(10*j), D(10)**(7*j)
        t = M/mu+(2*gamma*sigma2*M*r).sqrt()+gamma*mu*sigma2*r
        g = gamma*r-rate(M, t)
        assert g > r.ln()
        print(f"log-rate deficit at coefficient equality, M=10^{10*j}: {g:.5E}")


if __name__ == '__main__':
    weight()
    derivatives()
    series()
    sharpness()
