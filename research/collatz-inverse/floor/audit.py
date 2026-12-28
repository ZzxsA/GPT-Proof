"""Cross-check binary words, suffix charges, lifts and selected tail sums."""
from math import comb
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F

if not __debug__:raise SystemExit("Assertions required")
ref=run_path(str(Path(__file__).with_name("check.py")))

# Cyclic word inequality and suffix direction. Use the actual shortcut map
# on every input of rank n, rather than the probability recursion.
def small(n,a,b):
    groups=[0]*(n+1)
    seen=set()
    for x in range(1<<n,2<<n):
        y=x
        pos=[]
        height=[0]
        for i in range(n):
            if y%2:
                pos.append(i)
                y=(3*y+1)//2
            else:y//=2
            height.append(b*len(pos)-a*(i+1))
        word=tuple(pos)
        assert word not in seen
        seen.add(word)
        if min(height[1:])>0:groups[len(pos)]+=1
        t=max(i for i,w in enumerate(height) if w==min(height))
        past=[p for p in reversed(pos) if p<t]
        for j,p in enumerate(past,1):
            assert height[p]-height[t]==a*(t-p)-b*j>=0
            assert max(i for i in range(p,n+1) if
                       height[i]==min(height[p:]))==t
        # All powers of two cleared in the affine identity.
        assert (y<<n)==3**len(pos)*x+sum((3**j)<<p for j,p in enumerate(reversed(pos)))
    for k,c in enumerate(groups):
        if b*k<=a*n:assert c==0
        else:assert c*(k+1)*(b-a)<=comb(n,k)*(b*k-a*n+b-a)

for a,b in [(5,8),(27,43),(5057,10000)]:
    for n in range(1,15):small(n,a,b)
print("Complete octaves of ranks 1 to 14, three slopes: OK")

# Direct sums over the high-digit classes, without the threshold histogram.
a,b=27,43
C=ref["lifts"](a,b)
unit=ref["UNIT"]
assert unit==10**14
for q in [0,1,10,26,27,65,100,175,243]:
    hits=[]
    for y in range(512):
        j=0
        yes=True
        for t in range(1,10):
            j+=y&1
            y=(3*y+1)//2 if y&1 else y//2
            if 43*j+q<27*t:yes=False
        hits.append(yes)
    best=0
    for step in set(pow(3,j,512) for j in range(128)):
        for off in range(512):
            pay=[0,0,0]
            k=(off+128*step)%512
            for i in range(128,256):
                if hits[k]:pay[i%3]+=-( -unit//i )
                k=(k+step)%512
            best=max(best,sum(pay)-min(pay))
    assert best==C[q]
assert pow(3,128,512)==1
print("Nine margins and every high-digit multiplier, shift and exclusion: OK")

# The certificate advances counts. Here instead propagate the terminal
# payments backwards to every starting margin at once. With denominator
# (2*a-b) * 2**END * unit this is integer arithmetic through the final ceiling.
def dual(R):
    end=ref["END"]
    stop=R-7
    cap=119
    width=2*a-b
    values=[2*(h+a)*C[-1] for h in range(cap+1+(b-a)*end)]
    for m in range(end-1,0,-1):
        length=cap+1+(b-a)*m
        successors=values[b-a:]
        assert len(successors)==length
        left=[0]*a+values[:length-a]
        if m>=stop:
            base=[(x*width)<<(end-m) for x in C]
            add=base+[base[-1]]*(length-len(base))
            values=[x+y+z for x,y,z in zip(left,successors,add)]
        else:
            values=[x+y for x,y in zip(left,successors)]
    for h in range(-1,cap+1):
        expected=-(-values[h+b-a]//width)
        actual=ref["live"](a,b,h)[1][R-300]
        assert actual==expected

for R in (334,386,524):dual(R)
print("Backward terminal sums for all 121 margins at R=334,386,524: OK")

