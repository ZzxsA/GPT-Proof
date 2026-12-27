"""Check total mass and strict inequalities for the pruned transfer."""
from fractions import Fraction as F

D=[0,1,1]
den=3
for d in range(1,12):
    prev=D
    D=[0 if x%3==0 else prev[2*x%den]+(prev[((2*x-1)//3)%den] if x%9 in (2,8) else 0) for x in range(den*3)]
    den*=3
    units=[x for x in D if x]
    b=F(3,4)**d
    assert len(units)==den*2//3
    assert b*sum(units)==len(units)
    assert b*min(units)<1<b*max(units)
    print(f'd={d:2d} exact mass=1, min={float(min(units)*b):.8f}, max={float(max(units)*b):.8f}')
