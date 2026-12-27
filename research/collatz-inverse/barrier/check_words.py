"""Finite checks of individual identities. No test of an implied constant."""
from itertools import combinations, product
from math import log, log2, sqrt
from fractions import Fraction as F

def step(v):
    return (3*v+1)//2 if v%2 else v//2

def trajectory(x, n):
    seq = [x]
    for _ in range(n):
        seq.append(step(seq[-1]))
    return seq

def affine(bits):
    R, k = 0, 0
    for i, bit in enumerate(bits):
        if bit:
            R, k = 3*R + 2**i, k+1
    assert 0 <= R < 3**len(bits)
    return R, k

def carry_count(m, r, off):
    n = r+2*m
    lower = off*2**n+1
    seen, numerators, carries = set(), set(), set()
    for v in range(lower, lower+2**n):
        V = trajectory(v,n+m)
        bits = [x%2 for x in V[:-1]]
        P, U, W = bits[:r],bits[r:r+m],bits[r+m:n]
        R, k = affine(bits[:n])
        assert (R, k) not in numerators
        numerators.add((R, k))
        assert tuple(bits[:n]) not in seen
        seen.add(tuple(bits[:n]))
        p,i = affine(P)
        q,j = affine(U)
        s,l = affine(W)
        mod = 3**(i+j)
        A = (pow(2,-n,mod)*3**j*p+pow(2,-2*m,mod)*q)%mod
        B = pow(2,-m,3**k)*s%3**k
        e, rem = divmod(V[n]-3**l*A-B,3**k)
        assert not rem and (V[n]<<n)==v*3**k+R
        rep = (3**l*A+B+e*3**k)%2**m
        assert bits[n:]==[x%2 for x in trajectory(rep,m)[:-1]]
        assert -1 <= e-off <= 2
        carries.add(e-off)
    return len(seen), sorted(carries)

total=0
for m,r in ((1,0),(4,0),(5,3),(7,0),(6,4)):
    for off in (0, 2**109+381):
        count, carries=carry_count(m,r,off)
        total+=count
        print('m',m,'r',r,'offset bits',off.bit_length(),'words',count,'relative carries',carries)
print('tested words',total)

u=log2(3)
count=0
for n in range(1,7):
    for d in range(n,15):
        integers=set()
        for prev in combinations(range(1,d),n-1):
            S = prev+(d,)
            num=sum(3**i*2**(d-s) for i,s in enumerate(S))
            assert num not in integers
            integers.add(num)
            y=(num*pow(2,-d,3**n))%3**n+3**n*100
            a, state = 0, y
            for s in S:
                state,rem=divmod((state<<(s-a))-1,3)
                assert not rem and state%2==1
                a=s
            assert 3**n*state==2**d*y-num
            assert trajectory(state,d)[-1]==y
            if state%3==0:
                assert trajectory(4*state+1, d+2)[-1]==y
                assert (4*state+1)%3
            if state%3:
                assert any(((1<<g)*state-1)%9 in (3,6) for g in range(9,15))
            count+=1
print('tested inverse words',count)

def record(v, X, R, n, gamma):
    M,r,b,delta=log2(X),log2(R),.600,.064105
    A,B=.20750,.934
    def slope(w):
        z=gamma*r/max(w,r)
        return max(A-B*sqrt(z),(delta-z)/b)
    eta=slope(r)
    z0=(b*B-sqrt((b*B)**2-4*(b*A-delta)))/2
    x0=max(r,gamma*r/z0**2)
    c=B*sqrt(gamma*r)
    def potential(w):
        if w < r:
            return (w-r)/eta
        a=gamma/delta
        z=min(w,x0)
        value=b/delta*(z-r+a*r*log((z-a*r)/(r-a*r)))
        if w>x0:
            value+=(w-x0)/A+2*c*(sqrt(w)-sqrt(x0))/A**2
            value+=2*c*c/A**3*log((A*sqrt(w)-c)/(A*sqrt(x0)-c))
        return value
    path=trajectory(v,n)
    D=[0.]
    for x in path[:-1]:
        D.append(D[-1]+1-u*(x%2))
    k=min(range(n+1),key=lambda j:potential(M-D[j])+j)
    w=M-D[k]
    assert all(D[k]-D[i]>=eta*(k-i)-1e-9 for i in range(k))
    assert all(D[i]-D[k]<=slope(w)*(i-k)+1e-9 for i in range(k+1,n+1))
    # Reconstruct the exact inverse offset after any pattern.
    Rk,nodd=affine([x%2 for x in path[:k]])
    Y=F(Rk,2**k)
    assert (path[k]-Y)*2**k==v*3**nodd
    assert Y <= (1/(2**eta-1))/3+1e-9
    if path[k] > 2*Y:
        assert log2(path[k])-2<=w<=log2(path[k])+1e-9
    return k

tests=0
for gamma in (.007,.02,.04,.0625,.0637,.0641):
    ks=set()
    for i in range(1,400):
        X=2**(10+i%94)
        v=X+(i**9*18446744073709551557)%X
        R=2**(2+i%7)
        ks.add(record(v,X,R,10+i%160,gamma))
        tests+=1
    print('gamma',gamma,'distinct records',len(ks))
print('record checks passed',tests)


def adaptive(bits):
    n=len(bits)
    J=[0]
    for f in bits:
        J.append(J[-1]+f)
    # The crossing is tested by comparing exact integers.
    # u J_i >= (n-i) + u(E_n-E_j) for every j>=i is
    # 3^(J_i + J_j) 2^i >= 3^J_n 2^j.
    i=next(i for i in range(n+1)
           if all((3**(J[i]+J[j])<<i)>=(3**J[n]<<j) for j in range(i,n+1)))
    E=[q-j/u for j,q in enumerate(J)]
    r=n-i+u*(E[n]-min(E[i:]))
    assert u*J[i]>=r-1.e-9 and u*J[i]-r<=1+u+1.e-9
    L=(3**J[i]-1).bit_length()
    assert (L==0 and J[i]==0) or (L>0 and 2**(L-1)<3**J[i]<=2**L)
    R,k=affine(bits[i:])
    assert R<=n*2**L
    A,s=affine(bits[:i])
    assert s+k==J[n]
    assert 3**s<=2**L
    return i,L

for n in (4,8,12,16):
    seen=set()
    for bits in product((0,1),repeat=n):
        seen.add(adaptive(bits))
    assert adaptive((1,)*n)[1]>=n//2
    print('adaptive length',n,'tested',1<<n,'split/output pairs',len(seen))

