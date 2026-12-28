"""Exact score decoder and an independent shortest-path test. Python 3.10+."""
from random import Random

def score(j, total):
    # numerator and denominator of exp(3s)
    return 27**j, 1 << (6*total-4*j)

def invert(j, total, C):
    rev=[]
    power=3**(j-1)
    for _ in range(j-1):
        C-=power
        if C<=0: return None
        e=(C & -C).bit_length()-1
        if not 0<e<total: return None
        total-=e
        C>>=e
        rev.append(e)
        power//=3
    if C!=1 or total<1: return None
    return (total,*reversed(rev))

def decode(y, m, trace=None):
    """Returns a maximizer of 2 ln(A) - mu*length from the low m trits."""
    if m<0: raise ValueError("negative precision")
    y%=3**m
    tracker=0                         # twice P
    best=()
    top,bot=1,1
    mod=1
    for j in range(1,m+1):
        mod*=3
        passed=False
        trials=0
        for s in range(1+tracker//2,1+(tracker+3)//2):
            small=1+((y<<s)-1)%mod
            for C in range(small,6*mod+1,mod):
                trials+=1
                v=invert(j,s,C)
                if v is not None:
                    a,b=score(j,s)
                    if a*bot>top*b:
                        top,bot,best=a,b,v
                    tracker=2*s
                    passed=True
                    break
            if passed: break
        if not passed: tracker+=3
        assert 1<=trials<=12
        if trace is not None: trace.append((tracker,passed,trials))
    return best

def code(v):
    M=3**len(v)
    z=0
    for e in reversed(v): z=(1+3*z)*pow(2,-e,M)%M
    return z

def independent(m):
    # One of two successive legal initial gaps (<=4) leaves a unit,
    # since the children are a and 4a+1. Every unit has total <=4j.
    # Minimize over every possible first gap of a shortest word.
    INF=10**7
    rows=[[0]]
    for j in range(1,m+1):
        prev=rows[-1]
        n=len(prev)
        row=[INF]*(3*n)
        for z in range(3*n):
            if z%3:
                row[z]=min(e+prev[((z<<e)-1)//3%n]
                           for e in range(1,4*j+1) if (z<<e)%3==1)
                assert row[z]<=4*j
        rows.append(row)
    return rows,INF

def check():
    m=9
    rows,INF=independent(m)
    checked=failures=returns=0
    for depth in range(m+1):
        for z in range(3**depth):
            trace=[]
            v=decode(z,depth,trace)
            assert code(v)==z%3**len(v)
            a,b=score(len(v),sum(v))
            assert a>=b
            missing=False
            for j,(twice,success,tests) in enumerate(trace,1):
                d=rows[j][z%3**j]
                assert twice<=2*d and (not success or twice==2*d)
                if d<INF:
                    r,s=score(j,d)
                    assert a*s>=r*b
                if success and missing: returns+=1
                if not success: failures+=1
                missing=not success
            checked+=1
    assert returns>0
    print("all residue inputs at depths 0..9",checked)
    print("depths without a hit",failures,"recoveries at the next depth",returns)
    rng=Random(424526)
    checks=0
    for length in (21,32,89,128,300):
        for _ in range(12):
            k=rng.randrange(1,length+1)
            w=[]
            for j in range(k):
                e=1
                while rng.randrange(4)==0: e+=1
                w.append(e)
            z=code(w)+3**k*rng.randrange(3**(length-k))
            v=decode(z,length)
            assert code(v)==z%3**len(v)
            a,b=score(len(v),sum(v))
            r,s=score(k,sum(w))
            assert a*s>=r*b
            checks+=1
    print("longer planted words checked",checks)

if __name__=="__main__": check()

