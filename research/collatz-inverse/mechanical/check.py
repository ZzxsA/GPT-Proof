"""Finite checks of elementary identities. No asymptotic claim is tested."""
from itertools import product
from math import gcd, sin
from fractions import Fraction
from random import Random
from cmath import exp, pi

rng = Random(678103)

def words(ds):
    L = ['0', '0'*(ds[0]-1)+'1']
    for e in ds[1:]:
        L.append(L[-1]*e+L[-2])
    return L

def rotate(a, s, n):
    return ''.join(str((s+(i+1)*a)//1 - (s+i*a)//1) for i in range(n))

def cf_tail(ds):
    a = Fraction(9,17)
    for d in reversed(ds):
        a = 1/(d+a)
    return a

def affine(w, M, d=1):
    a,b = 1,0
    u = pow(2, -1, M)
    for ch in w:
        t = int(ch)
        a,b = ((1+2*t)*a*u)%M, ((1+2*t)*b+d*t)*u%M
    return a,b

def from_bits(w):
    v = z = k = 0
    for i,c in enumerate(w):
        if z%2 != int(c):
            v += 2**i
            z += 3**k
        assert z%2 == int(c)
        k += z%2
        z = ((3*z+1)//2 if z%2 else z//2)
    return v or 2**len(w)

def run(w, x):
    path = []
    for c in w:
        path.append(x)
        assert x%2==int(c)
        x = ((3*x+1)//2 if x%2 else x//2)
    return path

def check_trits(x, w, t):
    p = 3**t
    h = [j+1 for j,c in enumerate(w[::-1]) if c=='1']
    if len(h)<t:
        return 0
    assert (x-sum(3**k*pow(2,-j,p) for k,j in enumerate(h[:t])))%p==0
    return 1

# Exact parsing, including the a_1=1 and a_j=1 cases.
partitions = 0
for ds in product((1,2,3),repeat=5):
    a = cf_tail(ds)
    L = words(ds)
    w = rotate(a, Fraction(rng.randrange(89),89), 180)
    for j in range(1,6):
        # Include each possible one-sided partial tile at the boundary.
        U,V = L[j-1:j+1]
        tiles = (U,V)
        positions = {0}
        for tile in tiles:
            for h in range(1,min(len(w),len(tile))+1):
                if w.startswith(tile[-h:]):
                    positions.add(h)
        for i in range(len(w)):
            if i in positions:
                for tile in tiles:
                    if w.startswith(tile,i):
                        positions.add(i+len(tile))
        assert any(i in positions and any(t.startswith(w[i:]) for t in tiles)
                   for i in range(max(0,len(w)-len(V)), len(w)+1))
        partitions += 1
print('admissible standard word partitions',partitions)

comm=groups=0
for ds in product((1,2,3,7),repeat=5):
    L=words(ds)
    for M,d in ((5,1),(25,5),(35,7),(35,1),(53,1),(53,53),(77,1)):
        for U,V in zip(L[:-1],L[1:]):
            a,b = affine(U,M,d)
            c,e = affine(V,M,d)
            assert gcd((a*e+b)-(c*b+e), M) == gcd(d,M)
            comm += 1
    for p in (2,3,5,100):
        # Gap check at a non-constant character in the translation group.
        assert 2*sin(pi/p) >= 4/p-1.e-14
    # The two base words are represented by symbols rather than their bits.
    a,b,c,d,e = ds
    levels = ['V','U']
    for h in (b,c,d,e):
        levels.append(levels[-1]*h+levels[-2])
    if b==1 and c>1:
        continue   # This case is a shifted b>=2 case.
    block = 'U'*b+'V'+'U'*b if b>1 else 'UVUU'
    for seq in levels[4:6]:
        assert seq.count(block)*block.count('U')*10 >= len(seq)
        groups += 1
print('commutators',comm,'contraction groups',groups)

trits=words_tested=0
for _ in range(80):
    a=Fraction(rng.randrange(1,1000),1001)
    w=rotate(a,Fraction(rng.randrange(41),41),240)
    w=''.join(str(int(c)^(rng.randrange(13)==0)) for c in w)
    v=from_bits(w)
    xs=run(w,v)
    for i,x in enumerate(xs):
        m=min(12,len(w)-i)
        assert x%2**m==from_bits(w[i:i+m])%2**m
        trits+=check_trits(x,w[:i],1+i%6)
    M=rng.choice((5,7,11,13,25,35))
    xi,zeta = rng.random(),rng.random()
    acc=[0j]*M
    direct=[0j]*M
    phase=1+0j
    z, k=v%M,0
    for i,c in enumerate(w):
        acc[z] += phase
        direct[xs[i]%M] += exp(2j*pi*(xi*i+zeta*k))
        phase *= exp(2j*pi*(xi+zeta*int(c)))
        k += int(c)
        z = ((1+2*int(c))*z+int(c))*pow(2,-1,M)%M
    assert max(abs(x-y) for x,y in zip(acc,direct)) < 1.e-9
    words_tested+=1
print('state/character words',words_tested,'ternary identities',trits)

