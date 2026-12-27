"""Finite survival masses. Small depths use complete infinite geometric tails."""
import csv
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import ceil

def table(n, start_slack=0):
    # At total s after i gaps, test 2^(S_i) > 3^i * 2^r.
    # r is either 0 or 1. A safe total makes all later tests automatic.
    @lru_cache(None)
    def mass(i,s,z):
        if i==n:
            return F(1)
        if z%3==0:
            return F(0)
        mod=3**(n-i-1)
        period=2*mod
        limit=(3**n).bit_length()+start_slack
        begin=max(1,limit-s)
        denom=2**period-1
        v=F(0)
        for g in range(1,begin+period):
            a,r=divmod((z<<g)-1,3)
            if r or 2**(s+g)<=3**(i+1)*2**start_slack:
                continue
            if g>=begin:
                # Identical future words at gaps g+j*period.
                w=F(3*2**period,denom*2**g)
            else:
                w=F(3,2**g)
            v+=w*mass(i+1,min(limit,s+g),a%mod)
        return v
    return [mass(0,0,z) for z in range(3**n)]

rows=list(csv.DictReader(Path("maxima.tsv").read_text().splitlines(),delimiter="\t"))
assert [int(row["depth"]) for row in rows]==list(range(1,19))
alternate=list(csv.DictReader(Path("upper.tsv").read_text().splitlines(),delimiter="\t"))
assert len(alternate)==len(rows)
for n,(row,alt) in enumerate(zip(rows,alternate),1):
    assert int(alt['depth'])==n and alt['witness']==row['witness']
    assert int(row['contenders'])==1
    assert int(alt['runner_up_upper'])<int(alt['lower_trillionths'])
    lo=F(int(row['lower_units']),2**43)
    hi=F(int(row['upper_units']),2**43)
    a=F(int(alt['lower_trillionths']),10**12)
    b=F(int(alt['upper_trillionths']),10**12)
    assert max(lo,a)<=min(hi,b)
    assert hi-lo==F(2**(n+1),2**43) and b-a==F(2**(n+1),10**12)
    if n==10:assert F('3.37449080')<lo<=hi<F('3.37449081')
    if n==18:assert F('5.89888205')<lo<=hi<F('5.89888212')
print("matched witnesses and intersecting enclosures",len(rows))
old=[F(1)]
for n in range(1,7):
    t=table(n)
    row=rows[n-1]
    m=max(t)
    assert t.index(m)==int(row['witness'])
    assert int(row['lower_units'])<=m*2**43<=int(row['upper_units'])
    altrow=alternate[n-1]
    assert int(altrow["lower_trillionths"])<=m*10**12<=int(altrow["upper_trillionths"])
    assert sorted(t)[-2]*10**12<=int(altrow["runner_up_upper"])
    assert t.count(m)==1
    assert all(sum(t[z::len(old)])<=3*old[z] for z in range(len(old)))
    alt=table(n,1)
    assert all(t[4*z%len(t)]<=4*alt[z]<=4*t[z] for z in range(len(t)))
    print("depth",n,"exact maximum witness",t.index(m),"value %.9f"%float(m))
    old=t

# On the level set, compute the finite optimum by sorting and thresholding.
a=sorted(old,reverse=True)
for k in (0,1,4,25,111,317,len(a)):
    value=sum(a[:k])
    threshold=a[min(k,len(a)-1)]
    assert value==k*threshold+sum(max(w-threshold,F(0)) for w in old)
print("finite upper quantile tests",7)

def record(gaps):
    b=[F(1)]
    v=F(1)
    for g in gaps:
        v*=F(2**g,3)
        if v<=1: return False
        b.append(b[-1]*F(2**(7*g),3**8))
    return b[-1]<min(b[:-1])

def key(g):
    # Solve for the least root at the required precision.
    d=0
    a=0
    for j,s in enumerate(g):
        a+=3**j*pow(2,-(d+s),3**len(g))
        d+=s
    return a%3**len(g)

count=0
for n in range(1,9):
    for g in product((1,2,3),repeat=n):
        if not record(g):
            continue
        y=key(g)
        for chosen in (y,y+3**n,y+2*3**n):
            v=chosen
            for d in g:
                v,r=divmod((v<<d)-1,3)
                assert not r
            change=0 if v%3 else 2
            new=4*v+1 if change else v
            d=next(i for i in range(9,15) if (new<<i)%9==4)
            assert new%3 and ((new<<d)-1)//3%3
            # The bridge adds more than 2 to B=S*7/8-log2(3)*n.
            assert 2**(7*d)>3**8*2**16
            assert key(g[:-1]+(g[-1]+change,))==y
            count+=1
print("adjusted records and unit extensions",count)
