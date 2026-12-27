"""Diagnostics for the two-bit stability and the jump estimates."""
from math import exp, log, pi
from random import Random

a, b = log(2), log(3)
D = b-a
rng = Random(772301)

def F(s):
    return 1.5*b*exp(-(s%b))

def dist(s):
    return abs((s+b/2)%b-b/2)

def g(s):
    return int(s%b>=D)

# The midpoint grids are deliberately offset from all discontinuities.
N=1<<17
grid=[(j+.382)*b/N for j in range(N)]
for k, baseline in ((1,.5),(2,1/6)):
    v=sum(F(s)*(s>=k*D) for s in grid)/N
    assert abs(v-baseline)<3/N
    print('mean model observable',k,'%.8f'%v)
    threshold=F(k*D)
    ratios=[]
    for q in (2,3,5,11,41,127,513,2048):
        for sign in (-1,1):
            h=sign*b/q
            paid=sum(min(abs(F(s)-threshold),abs(F(s+h)-threshold))
                     for s in grid if (s>=k*D)!=((s+h)%b>=k*D))
            ratios.append(paid/(N*abs(h)))
    assert min(ratios)>.005
    print('minimum sampled disagreement cost/distance',k,'%.7f'%min(ratios))

J=12
h=2*D
r=min(.02, min(dist(k*a) for k in range(1,2*J+1))/4)
# Every sampled interval of J phases has an anchor well inside the arc.
for s in grid[::32]:
    assert any(h+.03<(s+k*a)%b<b-.03 for k in range(J))
print('anchor window',J,'near-threshold arc radius','%.8f'%r)

def check_local(bits, s):
    n=len(bits)-1
    u=[(s+k*a)%b for k in range(n+1)]
    target=[int(t>=D) for t in u]
    bad=[]
    for k in range(n):
        f,p=bits[k],bits[k+1]
        G,H=target[k],target[k+1]
        assert (G or H) and G*H==(u[k]>=h)
        zz=(1-f)*(1-p)
        assert f*p-G*H==(f-G)+(p-H)+zz
        bad.append(zz or (f*p!=G*H and dist(u[k]-h)>=r))
    for k in range(J,n-J):
        if bits[k]!=target[k]:
            assert any(bad[k-J:k+J+1])
    return sum(bad)

cases=0
for _ in range(4000):
    s=rng.random()*b
    word=[g(s+k*a) for k in range(130)]
    for _ in range(rng.randrange(1,35)):
        j=rng.randrange(len(word))
        word[j]^=1
    check_local(word,s)
    cases+=1
# Force a discrepancy right at the interior switching point.
for j in range(J,3*J):
    for eps in (-r/2,r/2):
        s=h+eps-j*a
        word=[g(s+k*a) for k in range(4*J+1)]
        for mask in range(1<<9):
            V=word[:]
            for i in range(9):
                V[j+i-4]^=(mask>>i)&1
            check_local(V,s)
            cases+=1
print('finite propagation tests',cases)

