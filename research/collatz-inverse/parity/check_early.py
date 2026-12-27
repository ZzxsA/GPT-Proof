"""Finite diagnostics of the relative-tail formula. Standard library only."""
from math import exp,log,pi,sqrt,floor,isclose
a,b=log(2),log(3)
mu=a-b/2
sig=b/(2*mu**1.5)
def gaussian(V,x):
 return exp(-x*x/(2*V))/sqrt(2*pi*V)
def check(L,lam):
 t=floor(L/mu-lam*sqrt(L))
 k=floor((L-L**.8)/mu)
 u=t-k
 n=L-mu*k
 assert isclose(sig**2*n+(b/mu)**2*k/4,sig**2*L,rel_tol=1e-13)
 for r in [k//3,k//2,2*k//3]:
  nr=n+b*(r-k/2)
  assert isclose(nr-u*a,L-t*a+r*b,abs_tol=1e-8)
  assert isclose(u-nr/mu,t-L/mu-b/mu*(r-k/2),abs_tol=1e-8)
 for i in [0,1,3,5,10,20,35]:
  lo=max(0,int(k/2-8*sqrt(k)));hi=min(k,int(k/2+8*sqrt(k)))
  val=sum(gaussian(k/4,r-k/2)*gaussian(sig**2*n,i-t+L/mu+b/mu*(r-k/2)) for r in range(lo,hi+1))
  ref=gaussian(sig**2*L,i-t+L/mu)
  assert isclose(val,ref,rel_tol=1e-11)
for L in (200, 440, 1200):
 for lam in (0,1,6,sig*sqrt(log(L))):
  check(L,lam)
print("Gaussian variance, phase, location and 84 mixture sums passed.")
