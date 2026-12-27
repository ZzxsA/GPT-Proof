"""Test exact reversal, grid rounding and restricted suffix count identities."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter

def gap_info(word):
    s=[0]+[i for i,x in enumerate(word,1) if x]
    g=tuple(b-a for a,b in zip(s,s[1:]))
    return s,g,len(word)-s[-1]

def V(s):
    return sum((F(3**j,2**d) for j,d in enumerate(s[1:])),F(0))

def mod(x,m):
    return x.numerator*pow(x.denominator,-1,m)%m

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

words=0
counter=0
for k in range(1,13):
    for rev in product((0,1),repeat=k):
        s,g,e=gap_info(rev)
        n=len(g)
        shifts=[F(2**j,3**sum(rev[:j])) for j in range(1,k+1)]
        cutoff=min([F(2)]+[F(2**j,3**i) for i,j in enumerate(s[1:],1)])
        assert cutoff==min(shifts)
        for a in (F(1),F(23,21),F(5,4),F(37,20)):
            # The initial height is R times 2^k/(a*3^n).
            # The final height is R/a and no previous one is <= R.
            h=shifts[-1]/a
            walk=[h]
            for bit in reversed(rev):
                h*=F(3**bit,2)
                walk.append(h)
            assert (min(walk[:-1])>1 and walk[-1]<=1)==(1<=a<cutoff)
        if cutoff>F(5,4):
            R=3**(n+6)
            y=4*R//5
            y-=(y-mod(V(s),3**n))%3**n
            x=F(2**k,3**n)*(y-V(s))
            assert x.denominator==1
            z=int(x)
            for bit in reversed(rev):
                assert z>R and z%2==bit
                z=step(z)
            assert z==y
            for q in range(n+1):
                fq=3**q
                r=mod(V(s[:q+1]),fq)
                nearest=4*R//5-(4*R//5-r)%fq
                assert 0<=F(4*R,5)-nearest<fq and (nearest-y)%fq==0
                counter+=1
        words+=1
print('exact reverse words',words,'tests of grid rounding',counter)

def gap_words(l,d):
    if l==0:
        if d==0:
            yield ()
        return
    for sub in combinations(range(1,d),l-1):
        yield tuple(b-a for a,b in zip((0,)+sub,sub+(d,)))

def sums(g):
    return [sum(g[:i]) for i in range(len(g)+1)]

def pure(g):
    return all(2**(7*s)>3**(8*i) for i,s in enumerate(sums(g)) if i)

count=0
for q in range(1,4):
    for l in range(q+1,7):
        for d in range(l,15):
            direct=Counter()
            sliced=Counter()
            for g in gap_words(l,d):
                if pure(g[:q]):
                    direct[mod(V(sums(g)),3**q)]+=F(3**q,2**d)
            for t in range(q,d-l+q+1):
                nfree=sum(1 for _ in gap_words(l-q,d-t))
                for g in gap_words(q,t):
                    if pure(g):
                        sliced[mod(V(sums(g)),3**q)]+=F(3**q,2**t)*F(nfree,2**(d-t))
            assert direct==sliced
            count+=1
print('exact compatible prefix convolutions',count)
