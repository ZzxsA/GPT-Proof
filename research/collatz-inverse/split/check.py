"""Exact small quotient laws. No truncation in the collision calculation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

def step(weights,base):
    n=len(weights)
    m=3*n
    r=2*n
    out=[F(0)]*m
    for e in range(1,r+1):
        a=pow(2,-e,m)
        p=F((base-1)*base**(r-e),base**r-1)
        for x,b in enumerate(weights):
            if b:
                out[(1+3*x)*a%m]+=p*b
    return out

# P and Q are probability masses. energy[n] = 3^n sum_z P_n(z)^2.
P=Q=[F(1)]
mix=[[F(1)]]
energy=[F(1)]
for j in range(1,6):
    n=3**j
    P1=step(P,2)
    Q1=step(Q,4)
    # mix[k] = 3^j times the joint mass of the common code and split k.
    continued=[step(row,4) for row in mix]
    diagonal=[sum(v) for v in zip(*continued)]
    full=[n*v*v for v in P1]
    first=[a-b for a,b in zip(full,diagonal)]
    # Compute the two-letter branch sum directly. Equal gap residue need
    # not mean identical gap, so remove only the literal equal-gap mass.
    r=2*len(P)
    first_alt=[F(0)]*n
    branch_total=[F(0)]*n
    diff=F(2,2**r+1)
    for e in range(1,r+1):
        a=pow(2,-e,n)
        p=F(2**(r-e),2**r-1)
        for x,b in enumerate(P):
            if not b:continue
            y=(1+3*x)*a%n
            first_alt[y]+=n*p*b*(2*branch_total[y]+diff*p*b)
            branch_total[y]+=p*b
    assert first_alt==first and all(v>=0 for v in first)
    assert all(bool(v)==(i%3!=0) for i,v in enumerate(first))
    mix=[first,*continued]
    assert mix[-1]==Q1
    energy.append(sum(full))
    assert sum(diagonal)==energy[j-1]
    for k in range(j):
        assert sum(mix[k])==energy[j-k]-energy[j-k-1]
    # Projection under K >= i gives the q law at that precision.
    for i in range(j+1):
        m=3**i
        row=[sum(a) for a in zip(*mix[i:])]
        assert [sum(row[z::m]) for z in range(m)]==[
             sum(Q1[z::m])*energy[j-i] for z in range(m)]
    print("split law",j,"energy %.7f"%float(energy[-1]))
    P,Q=P1,Q1

# Use a finite alphabet for this separate posterior chain-rule identity.
def code(w):
    m=3**len(w)
    z=0
    for e in reversed(w):z=(1+3*z)*pow(2,-e,m)%m
    return z

alphabet=range(1,6)
def prob(w):
    return F(3**len(w)*4**(5*len(w)-sum(w)),(4**5-1)**len(w))

count=0
den=[]
num=[]
for j in range(7):
    d=Counter()
    t=Counter()
    for w in product(alphabet,repeat=j):
        z=code(w)
        d[z]+=prob(w)
        if j:t[(z,w[0])]+=prob(w)
    den.append(d)
    num.append(t)
    assert sum(d.values())==1
    for w in product(alphabet,repeat=j):
        p=F(1)
        for i,e in enumerate(w):
            z=code(w[i:])
            p*=num[j-i][z,e]/den[j-i][z]
        assert p==prob(w)/den[j][code(w)]
        count+=1
print("posterior factorizations on finite alphabets",count)
