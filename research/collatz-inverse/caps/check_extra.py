#!/usr/bin/env python3
"""Independent checks on the capped-tree identities. Python 3, no packages.
All assertions above check_scale use exact rational/integer arithmetic."""
from fractions import Fraction as F
from math import comb, exp, floor, log, log2, pi, sqrt, fsum
from itertools import accumulate
from random import Random
from cmath import exp as cexp
SEED = 27122026
THETAS = (F(0), F(1,16), F(2,5), F(7,8), F(1))

def T(x):
    return (3*x+1)//2 if x%2 else x//2

def path(x,cap=None):
    seen,seq = {},[]
    while (cap is None or x<=cap) and x not in seen:
        seen[x]=len(seq)
        seq.append(x)
        x=T(x)
    if cap is not None and x<=cap:
        seq=seq[:seq.index(min(seq[seen[x]:]))+1]
    return seq

def factors(seq):
    odd=list(accumulate((x%2 for x in seq),initial=0))
    return [F(x<<i,seq[0]*3**odd[i]) for i,x in enumerate(seq)]

def direct_heights(seq,theta):
    h=[F(seq[-1])]
    for x in reversed(seq[:-1]):
        h.append((2*h[-1]-theta)/3 if x%2 else 2*h[-1])
    return h[::-1]

def check_local():
    calls=kept=front=partial=0
    for cap in (2,5,9,15,31,32,33,41,55,64,79,83,101,126,127,128,136,190,
                255,256,257,400,500,623,729,900):
        for start in range(1,cap+1):
            seq=path(start,cap)
            r=min(range(len(seq)),key=lambda i:(seq[i]**8)<<i)
            b=seq[r]
            gain=factors(seq[r:])[-1]
            # Recover gaps from the input parities, read in reverse.
            gaps=[j+1 for j,x in enumerate(reversed(seq[:r])) if x%2]
            n=len(gaps)
            t=gaps[-1] if gaps else 0
            j=r-t
            Y=list(accumulate((F(3**i,1<<g) for i,g in enumerate(gaps)),initial=F(0)))
            wt=F(3**n,1<<t)
            assert start==(b-Y[-1])*(1<<j)/wt
            for i,g in enumerate(gaps,1):
                x=(b-Y[i])*F(1<<g,3**i)
                assert x==seq[r-g] and x**8 > b**8 << g
            for theta in THETAS:
                calls+=1
                H=direct_heights(seq,theta)
                y=b*(theta+(1-theta)*gain)
                v=y-theta*Y[-1]
                assert y==H[r] and v*(1<<j)/wt==H[0]
                peaks=[(y-theta*Y[i])*F(1<<(g-1),3**i) for i,g in enumerate(gaps)]
                assert max(peaks+[H[0]])==max(H[:r+1])
                if max(H)<=cap:
                    kept+=1
                    if H[0]*2>cap:
                        front+=1
                        assert wt*F((2*start)%3,1<<(j+1))/v==((2*start)%3)/(2*H[0])
                elif H[0]<=cap and max(H[r:])<=cap:
                    partial+=1
    print("Local",dict(cases=calls,kept=kept,frontier=front,intermediate_cap_failure=partial))

def check_skipped_dates():
    seq=path(9)[:5]
    assert seq==[9,14,7,11,17]
    C=factors(seq)
    M=list(accumulate((x/c for x,c in zip(seq,C)),max))
    dates=[k for k in range(len(seq)-1) if M[k+1]>M[k]]
    assert dates==[0,3]
    k,l=dates
    gap_ratio=C[l]*M[l]/(C[k]*M[k+1])
    assert gap_ratio==C[l]/C[k]>C[k+1]/C[k]
    p=path(27)[:6]
    assert p==[27,41,62,31,47,71]
    for theta in THETAS:
        H=direct_heights(p[:5],theta)
        assert H[2]==max(H)==62+F(2,3)*(1-theta)
    D=factors(p)
    assert D[4]*max(x/c for x,c in zip(p,D))==F(141,2)
    print("Nonconsecutive cores",dates,"gap ratio",gap_ratio,"height at 62 checked")

def check_cores():
    rng=Random(SEED)
    data=[]
    for b in range(1,1600):
        seq=path(b)
        data.append((seq,factors(seq),True))
    for _ in range(128):
        seq=[rng.randrange(1,10**5)]
        for i in range(50):
            seq.append(max(seq)+rng.choice([0,0,1,10]) if i%3==0 else rng.randrange(1,100001))
        C=[F(1)]
        for x in seq[:-1]:
            C.append(C[-1]*rng.choice([F(1),F(1),F(3*x+1,3*x),F(1001,1000)]))
        data.append((seq,C,False))
    actual=synthetic=partial=rejected=equal=0
    for seq,C,isreal in data:
        maxima=list(accumulate(seq,max))
        M=list(accumulate((x/c for x,c in zip(seq,C)),max))
        # Logarithms turn the products below into sums of interval lengths.
        excess={theta:F(1) for theta in THETAS}
        for k,nxt in enumerate(seq[1:]):
            if nxt<=maxima[k]:
                assert M[k+1]==M[k]
                continue
            if isreal:
                actual+=1
            else:
                synthetic+=1
            for theta in THETAS:
                p=max(x*(theta+(1-theta)*C[k]/c) for x,c in zip(seq[:k+1],C))
                if isreal:
                    assert max(direct_heights(seq[:k+1],theta))==p
                assert p>=maxima[k]
                if M[k+1]>M[k]:
                    assert p<=C[k]*M[k]<C[k]*M[k+1]<=nxt
                elif nxt>p:
                    partial+=1
                if p>=nxt:
                    rejected+=1
                if p==nxt:
                    equal+=1
                excess[theta]*=max(F(1),nxt/p)*M[k]/M[k+1]*C[k]/C[k+1]
        for theta in THETAS:
            assert excess[theta]**theta.denominator <= C[-1]**theta.numerator
    print("Cores",dict(actual_records=actual,synthetic_records=synthetic,
               accepted_empty_core=partial,rejected=rejected,equal=equal))

def check_mergers():
    rng=Random(SEED+1)
    count=0
    for _ in range(80):
        # Two different initial tracks reaching the same state.
        z=rng.randrange(50,200)
        suffix=[z]
        for i in range(80):
            a=suffix[-1]
            suffix.append(a+1 if i%4 else 2*a+rng.randrange(0,10))
        c=[F(1)]
        for i,v in enumerate(suffix[:-1]):
            c.append(c[-1]*(F(3*v+1,3*v) if i%5 else 1))
        tracks=[]
        for _ in range(2):
            C=F(rng.randrange(100,300),100)
            old_peak=rng.randrange(z,10*z)
            M=list(accumulate((F(x)/(C*y) for x,y in zip(suffix,c)),max,
                              initial=old_peak))[1:]
            tracks.append([(C*c[k]*M[k],C*c[k]*M[k+1]) for k in range(len(c)-1)])
        cutoff=next(k for k in range(len(suffix)-1) if suffix[k]/c[k]>30*z)
        assert tracks[0][cutoff:]==tracks[1][cutoff:]
        count+=len(c)-1-cutoff
    print("Merged synthetic dates",count)

def check_renewal():
    n=48
    tau=[]
    states={0:1}
    for t in range(1,n+1):
        nxt={}
        for i,cnt in states.items():
            for b in (i,i+1):
                if 3**b>1<<t:
                    tau.append((t,b,cnt))
                else:
                    nxt[b]=nxt.get(b,0)+cnt
        states=nxt

    def m0(B,l):
        return sum((F(comb(l,b),3**b) for b in range(l+1) if B*3**b>=1<<l),F(0))/B

    checks=0
    for B in (F(1),F(3,2),F(5,3),F(16,9),F(10),F(64),F(2**20,3**12)):
        stars=[]
        states={0:1}
        for l in range(n+1):
            stars.append(sum(F(c,3**b) for b,c in states.items())/B)
            lhs=stars[l]
            rhs=m0(B,l)
            for t,b,c in tau:
                if t>l:
                    continue
                lhs-=F(c,3**b)*stars[l-t]
                rhs-=F(c,1<<t)*m0(B*F(3**b,1<<t),l-t)
            assert lhs==rhs
            checks+=1
            nxt={}
            for i,c in states.items():
                for b in (i,i+1):
                    if B*3**b>=1<<(l+1):
                        nxt[b]=nxt.get(b,0)+c
            states=nxt
    print("Renewal exact coefficients",checks)

def check_scale():
    D=2-log2(3)
    a=4*pi*pi/D**3
    ln2=log(2)
    print("Spectral check (finite truncation only)")
    print(" S      q      r*sigma   stability(+4)  max_block_l1   abs.err")
    for S in (16,64,256,1024,4096,16384,65536,262144,1048576):
        r=sqrt(S)
        R=int(100*r)
        q=next(n for n in range(1,R+1) if abs(n*D-round(n*D))<=1/R)
        assert all(abs(n*D-round(n*D))>=1/(2*q) for n in range(1,q))
        def coeffs(s):
            return [2/D*exp(-a*s*(n*D-round(n*D))**2)/abs(ln2+2j*pi*n)
                    for n in range(1,128*int(r)+1)]
        b=coeffs(S)
        sigma=sqrt(2*fsum(x*x for x in b))
        stab=2*fsum(x*x for x in coeffs(S+4))/sigma**2
        m=S/D+19/23
        err=0.
        for n in sorted(range(1,len(b)+1),key=lambda n:-b[n-1])[:4]:
            delta=n*D-round(n*D)
            if b[n-1]<1e-15*sigma:
                continue
            gauss=sum(sqrt(D/(pi*S))*exp(-D**3*(j-m)**2/(4*S))*
                      cexp(-2j*pi*delta*(j-m)) for j in range(floor(m-55*r),floor(m+55*r)+1))
            test=2/D*exp(-a*S*delta**2)
            err=max(err,abs(gauss-test))
        assert err<1e-8
        blocks=[sum(b[(1<<j)-1:(2<<j)-1])/sigma for j in range(len(b).bit_length())]
        print(f"{S:7d} {q:6d} {r*sigma:11.6g} {stab:14.8g} {max(blocks):13.6g} {err:10.2g}")

if __name__=="__main__":
    check_local()
    check_cores()
    check_skipped_dates()
    check_mergers()
    check_renewal()
    check_scale()
