"""Independent finite tests of the coding and counting identities."""
from itertools import combinations
from collections import defaultdict
from fractions import Fraction as F
from math import comb

def bits(x,n):
    for _ in range(n):
        yield x%2
        x=(3*x+1)//2 if x%2 else x//2

def T(x):
    return (3*x+1)//2 if x%2 else x//2

def histories(word):
    j=len(word)
    m=3**j
    s=sum(word)
    z=0
    for e in reversed(word):
        z=(3*z+1)*pow(2,-e,m)%m
    root=z if z%2 else z+m
    x=root
    for e in word:
        x,r=divmod((x<<e)-1,3)
        assert r==0 and x%2
    expected=''.join("1"+"0"*(e-1) for e in reversed(word))
    assert list(bits(x,s+1))==list(map(int,expected+"1"))
    return (j,z),(s,x,word[0],root)

def check_align():
    bycode=defaultdict(list)
    for l in range(1,14):
        for j in range(1,l+1):
            for subset in combinations(range(1,l),j-1):
                cuts=(0,*subset,l)
                word=tuple(b-a for a,b in zip(cuts,cuts[1:]))
                key,data=histories(word)
                bycode[key].append(data)
    seen=set()
    ds=set()
    # Exact Radon--Nikodym and transfer algebra with rational parameters
    # eta=3/5, t=2, alpha=9/10. exp(lambda) is defined by the weight identity.
    b0=F(3,5)
    al=F(9,10)
    W2=F(27,2)
    E=W2*(1-al)/al
    for (j,z),group in bycode.items():
        for (s,x,e,root),(l,v,f,root2) in combinations(sorted(group),2):
            if e==f:continue
            assert s<=l and root==root2
            d=l-s
            h=v-(x<<d)
            assert (j,z,s,x,d,h) not in seen
            seen.add((j,z,s,x,d,h))
            ds.add(d)
            a,c=x,v
            r=0
            for _ in range(d): r+=c%2; c=T(c)
            assert r==sum(bits(h,d))
            i=count=0
            out=r
            while (a,count)!=(c,out) and i<s:
                count+=a%2; out+=c%2; a=T(a); c=T(c); i+=1
            assert j<=i<=s and count==out==j and a==c
            assert a==root*2**(s-i)
            assert ((1-al)**(2*i)*W2**(2*j-r)
                    ==(al**j*(1-al)**(i-j)*E**j)**2/W2**r)
            assert al**j*(1-al)**(s-j)==E**(-j)*F(3**j,2**s)**2*b0**j*(1-b0)**(s-j)
    print("aligned pairs through total 13",len(seen),"total differences",sorted(ds))

def waits():
    trials=0
    for a in range(1,65):
        L=(a+1).bit_length()+3
        assert len({pow(3,x,2**L) for x in range(a+1)})==a+1
        for z in (-5,-1,1,7):
            for n in range(12):
                u=z<<a
                j=0
                v=n
                for i in range(a):
                    assert u%2==0
                    j+=v%2
                    u=(3**(v%2)*u)//2
                    v=T(v)
                assert u%2==1 and u==3**j*z
                trials+=1
    print("tied waits with binomial count updates",trials)
    for d in range(14):
        hist=[0]*(d+1)
        for h in range(-(1<<d),0):
            hist[sum(bits(h,d))]+=1
        assert hist==[comb(d,r) for r in range(d+1)]
    print("shift-period counts through depth",d)

if __name__=="__main__":
    check_align()
    waits()


def ln(x):
    x=F(x)
    if x<1:
        a,b=ln(1/x)
        return -b,-a
    z=(x-1)/(x+1)
    assert 0<=z<=F(1,2)
    a=2*sum(z**(2*i+1)/(2*i+1) for i in range(40))
    b=a+2*z**81/(81*(1-z*z))
    den=10**18
    return F(a*den//1,den),F(b*den//1+1,den)

def constants():
    l2,h2=ln(2)
    l3,h3=ln(3)
    lo,hi=l2/h3,h2/l3
    assert F('.63092975')<lo<hi<F('.63092976')
    assert hi<F(3,4)
    # KL is decreasing to the left of .75.
    lam=(hi*ln(4*hi/3)[0]+(1-hi)*ln(4*(1-hi))[0])/hi
    top=(lo*ln(4*lo/3)[1]+(1-lo)*ln(4*(1-lo))[1])/lo
    assert F('.05497947')<lam<=top<F('.05497948') and lam*lo>F('.0346')
    t=ln(4*(1-lo))[1]/l2
    s=F(4,5)
    assert t<s and s-t+lam/ln(F(3,2))[1]>F('.373')
    B=F('1.307483')
    assert hi/(1-hi)<B**2
    rho=ln(1+B)[1]/l2
    a,b=F('1.46104437'),F('1.82383408')
    assert a**1000<2**547 and b**1000>3**547
    z=3*b/(4*a-1)
    th=F('.69')
    assert th*rho<F('.8324')
    assert th*(s-t)+(1-th)*F('.547')>F('.3338')
    assert th*lam-(1-th)*ln(z)[1]>F('.00018')
    p=F(7,6)+F(1,10000)
    q=F('.9999')
    l=10**6
    assert p*(1-F(2,l))-(2-F('.8324'))*(1-2*p/l)<F('-.0002')
    assert 2*p*(1-F(2,l))-(2+F('.3338'))*(1-2*p/l)<F('-.0002')
    assert F(8,7)<1+q*(1-1/p)
    print("interaction: all interval comparisons verified; moment",p,"weighted",F(8,7))

if __name__=="__main__":
    constants()

