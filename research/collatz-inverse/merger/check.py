"""Rational verification of exponent inequalities and small merger cylinders."""
from fractions import Fraction as F
from collections import Counter

def atanh_log(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    n=24
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))

def log(x):
    x=F(x)
    assert x>0
    k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    a,b=atanh_log(x)
    c,d=atanh_log(F(2))
    return a+min(k*c,k*d), b+max(k*c,k*d)

def div(p):
    return p*log(p*4/3)[0]+(1-p)*log((1-p)*4)[0]

def rates():
    k,p=F(107,10000),F(7255,10000)
    h=-k*log(k)[0]-(1-k)*log(1-k)[0]
    d=(p*log(3)[0]-log(2)[1])/log(F(3,2))[1]
    assert d>k
    rates=[k*log(F(4,3))[0]/2, div(p),
           (d-k)*log(F(4,3))[0]-h-k*log(F(5,2))[1]]
    for a,b in zip(rates,[".0015390",".001567",".001638"]):
        assert a>F(b)>F(1,650)
    t=F(1301,1000)
    assert t*div(1/t)>F(".00122")
    assert t/650-F(".001001")>F(".001")
    print("rates, lower bounds truncated at nine places",
          [int(r*10**9) for r in rates+[t*div(1/t)]])

def multiplicity():
    level=[(0,0)]
    for L in range(1,17):
        level+= [(k+1,3*c+2**(L-1)) for k,c in level]
        assert len(set(level))==2**L
        counts=Counter((k,c%3**k) for k,c in level)
        peak=[0]*(L+1)
        for (k,z),n in counts.items():
            peak[k]=max(peak[k],n)
        assert peak[-1]==1
        assert all(peak[k]<=2**(L-k)-1 for k in range(L))
        assert 2*sum(t*3**k for k,t in enumerate(peak))<=5*3**L
    print("numerator multiplicities through binary length",L,peak)

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def mergers():
    # Compute real offsets of integer starts and compare to rational recurrence.
    count=trials=0
    for r in range(4):
        for h in range(-9,10):
            for x in range(256):
                a,b=x,3**r*x+h
                diff=r
                j=m=l=0
                D=F(h,3**r)
                base=max(1,abs(D))
                trials+=1
                for i in range(9):
                    assert 3**max(diff,0)*D==b-F(3)**diff*a
                    u=3**max(diff,0)*D
                    assert u.denominator%2 and u.numerator%2==(a-b)%2
                    if diff==0:
                        assert D.denominator==1
                        if a==b:
                            assert 3**j*base<=2**i*F(3,2)**(m+l)
                            count+=1
                            break
                    t,z=a%2,b%2
                    m+=t!=z
                    l+=t==z and diff!=0
                    j+=t
                    v=diff+z-t
                    gain=z+max(diff,0)-max(v,0)
                    assert gain in (0,1)
                    new=(3**gain*D+F(z,3**max(v,0))-F(t,3**max(-v,0)))/2
                    assert max(1,abs(new))*3>=3**gain*max(1,abs(D))
                    if not diff and t==z:
                        assert 2*max(1,abs(new))==3**t*max(1,abs(D))
                    D,diff,a,b=new,v,step(a),step(b)
    print("affine cylinders",trials,"with mergers through time eight",count)

if __name__=="__main__":
    rates()
    multiplicity()
    mergers()

