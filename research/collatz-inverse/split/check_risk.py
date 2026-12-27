"""Two-sided bounds on the tilted-word error. All comparisons are integral."""
from fractions import Fraction as F

def advance(v, whole, j):
    # Compute output mass for a free next letter (whole=True), or
    # best joint mass for the prefix being decoded (False).
    m=3*len(v)
    z=1
    order=[]
    for _ in range(2*len(v)):
        z=z//2 if z%2==0 else (z+m)//2
        order.append((z,3*v[((2*z-1)//3)%len(v)] if z%3==2 else 0))
    assert z==1
    out=[0]*m
    if whole:
        scale=4**len(order)
        u=0
        for z,w in order:
            u=(u+w*scale)//4
        # u/scale is the value after one circuit starting at zero.
        for z,w in order:
            a,r=divmod(u+w*(scale-1),4)
            assert not r
            u=out[z]=a
        den=(scale-1)
        assert sum(out)==den*sum(v)
        for z,w in order:
            assert 4*out[z]==out[2*z%m]+den*w
    else:
        # Two circuits suffice. Repeating a letter period only
        # decreases the weight. Any optimal gap is at most 4*j.
        shift=8*j
        den=1<<shift
        u=0
        for _ in range(2):
            for z,w in order:
                u=out[z]=max(u,den*w)//4
        for z,w in order:
            assert 4*out[z]==max(out[2*z%m],den*w)
    return out,den


def direct(v,whole):
    m=3*len(v)
    out=[F(0)]*m
    for e in range(1,2*len(v)+1):
        a=pow(2,-e,m)
        w=F(3,4**e)
        if whole:
            w/=1-F(1,4**(2*len(v)))
        for x,c in enumerate(v):
            z=a*(3*x+1)%m
            if whole:out[z]+=w*c
            else:out[z]=max(out[z],w*c)
    return out

def risk(b,depth):
    v=[1]
    den=1
    prev=F(0)
    for j in range(1,depth+1):
        whole=j<=b
        out,d=advance(v,whole,j)
        if j<=5:
            assert direct(v,whole)==[F(x,d) for x in out]
        v=out
        den*=d
        p=1-F(sum(v),den)
        assert prev<=p<1
        prev=p
        if j in [5,8,10,depth]:
            print("radius",b,"length",j,"floor(10^6 error)",p*10**6//1)
    return p

def lower_cdf(D,steps):
    # i stands for x=D/(D-i). Bound Pr(R_j < x) simultaneously for all j.
    Q=1<<40
    row=[max(0,Q-((5*Q*(D-i)+2*D-i-1)//(2*D-i))) for i in range(D)]
    targets=[]
    for i in range(D):
        ids=[]
        for e in range(1,100):
            a=D-((D*(D-i)*(1<<e)+2*D+i-1)//(2*D+i))
            if a<=0:break
            ids.append(a)
        targets.append(ids)
    for _ in range(steps):
        new=[]
        for i,ids in enumerate(targets):
            n=0
            for a in reversed(ids):
                n=(n+3*row[a])//4
            new.append(max(n,row[i]))
        row=new
    return F(row[2*D//3],Q)

if __name__=="__main__":
    limits=[risk(b,11) for b in range(6)]
    assert all(x>y for x,y in zip(limits,limits[1:]))
    assert [int(p*10**6) for p in limits]==[273666,225244,179878,141459,109475,83133]
    assert 1-F(2,3)**17>F(4096,1366)-2
    cdf=lower_cdf(4096,140)
    assert cdf==F(671229035025,2**40)
    bound=1-F(3,4)*cdf
    assert bound<F(542141,10**6)
    print("exact recovery error, uniform upper bound ceil(10^6 error)",-((-bound*10**6)//1))

