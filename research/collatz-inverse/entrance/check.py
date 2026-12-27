"""Finite checks of the exact gap cut and first-entry clock conventions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb

def prefix(values):
    x=0
    for g in values:
        x+=g
        yield x

def words(l,d):
    if not l:
        if not d:
            yield ()
        return
    for c in combinations(range(1,d),l-1):
        yield tuple(i-j for i,j in zip(c+(d,), (0,)+c))

def residue(g):
    M=3**len(g)
    return sum(3**j*pow(2,-s,M) for j,s in enumerate(prefix(g)))%M

def slope(g):
    return [F(2**(7*s),3**(8*j)) for j,s in enumerate(prefix(g),1)]

def band(g,width):
    return all(2**s>width*3**i for i,s in enumerate(prefix(g),1))

def test_cut():
    count=0
    for l in range(1,8):
        for d in range(l,15):
            data=list(words(l,d))
            assert len(data)==comb(d-1,l-1)
            for g in data:
                c=slope(g)
                j=c.index(min(c))+1
                y=residue(g)+3**l
                v=y
                for b in g[:j]:
                    v,r=divmod((v<<b)-1,3)
                    assert r==0
                assert v%3**(l-j)==residue(g[j:])
                assert min(slope(g[j:]),default=2)>1
                for width in (F(1),F(7,5),F(5,3),F(2)):
                    assert band(g,width)==band(g[:j],width)
                    count+=1
    return count

def t(x):
    return x//2 if x%2==0 else (3*x+1)//2

def entry(x,R):
    y=x
    bits=[]
    while y>R:
        assert len(bits)<500
        bits.append(y%2)
        y=t(y)
    g=[]
    a=0
    for b in reversed(bits):
        a+=1
        if b:
            g.append(a)
            a=0
    assert y%3**len(g)==residue(g)
    z=y
    for b in g:
        z,r=divmod((z<<b)-1,3)
        assert r==0 and z>R
    assert x==z<<a
    s=0
    v=x
    while v>R:
        v=3*v+1 if v%2 else v//2
        s+=1
    assert v==y and s==len(bits)+len(g)
    if len(bits)>3 and x>R*8:
        z=t(t(t(x)))
        m=sum(w%2 for w in (x,t(x),t(t(x))))
        assert 8*z-3**m*x>=0
        assert len(bits[3:])==len(bits)-3 and sum(bits[3:])==len(g)-m
        assert 8*t(t(t(x+8*21)))-8*z==8*3**m*21
    return len(g)

print('survival thresholds checked',test_cut())
tests=[entry(x,R) for R in (1,7,51,256,1001) for x in range(R+1,R+1501)]
print('first entries and unaccelerated clocks',len(tests),'max gaps',max(tests))

# Finite drift identity, with the increments scaled to integers.
def finite_drift(length):
    inf=0
    gain=0
    for bits in product((0,1),repeat=length):
        values=list(prefix(53-84*b for b in bits))
        v=min(values)
        gain+=max(0,v)
        inf+=min(0,v)
    return F(inf,1<<length),F(gain,1<<length)

before=F(0)
for k in range(1,15):
    cur,val=finite_drift(k)
    assert val==11+before-cur
    before=cur
print('exact finite drift identities',14)
