"""Integer recurrence for the peak probability and the limiting mean."""
from fractions import Fraction as F
from math import comb
from itertools import product

rho=F(966,1000)
# (1+sqrt(3))**2 / 8 < rho**2.
assert 4*rho*rho-2>0 and (4*rho*rho-2)**2>3

N=1700
a,b=[1],[1]
cut=0
partial=F(1)
# P(a,b,n,k) = sum_{j<=k} choose(n,j) a^j b^(n-j).
# Increment n and update just the boundary, where the walk changes sign.
acc={(1,1):1,(9,1):1,(3,1):1,(1,3):1}
for n in range(1,N+1):
    new=cut+int(3**(cut+1)<2**n)
    assert 3**new < 2**n < 3**(new+1)
    for p,q in acc:
        if new>cut:
            term=(comb(n-1,new)*p**new*q**(n-new)) if new<n else 0
        else:
            term=-comb(n-1,new)*p**(new+1)*q**(n-1-new)
        acc[p,q]=acc[p,q]*(p+q)+term
        if n<=20:
            assert acc[p,q]==sum(comb(n,j)*p**j*q**(n-j) for j in range(new+1))
    cut=new
    # E min(1,W_n^2) and E min(1,W_{-n}^2).
    forward=1-F(acc[1,1],2**n)+F(acc[9,1],8**n)
    backward=F(acc[3,1],4**n)+F(4**n-acc[1,3],3**n)
    partial+=forward+backward
    a=[x+y if j<=cut else 0 for j,(x,y) in enumerate(zip([0]+a,a+[0]))]
    b=[3*x+y if j>cut else 0 for j,(x,y) in enumerate(zip([0]+b,b+[0]))]
    if n<=12:
        low=high=pf=pb=0
        for v in product((0,1),repeat=n):
            L=[F(3**sum(v[:i]),2**i) for i in range(1,n+1)]
            wt=F(3**sum(v),4**n)
            low+=max(L)<1
            high+=3**sum(v)*(min(L)>1)
            pf+=min(1,L[-1]**2)*F(1,2**n)
            pb+=min(1,1/L[-1]**2)*wt
        assert (sum(a),sum(b),forward,backward)==(low,high,pf,pb)

a=F(sum(a),2**N)
b=F(sum(b),4**N)
err=rho**(N+1)/(1-rho)
assert err<F(1,10**23)
def digits(name,x,y,k=20):
    scale=10**k
    assert x<=y and int(x*scale)==int(y*scale)
    i=int(x*scale)
    print(f"{name} = {i//scale}.{i%scale:0{k}d}...")
digits("future survival",a-err,a)
digits("past survival",b-err,b)
digits("strict peak",(a-err)*(b-err),a*b)
digits("mean",partial,partial+2*err)
print("checked through",N,"steps")

