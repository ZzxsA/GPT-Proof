"""Exact calculations for the fixed-ceiling inequalities. Standard library."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

Q=10**32
def up(t,m=Q):return F(-(-t*m//1),m)
@lru_cache(None)
def root2(x,y):
    """Upper bound for 2^(x/y) for small integers x,y with x<=0."""
    assert x<=0 and y>0
    d,e=0,Q
    z=Q**y
    while d+1<e:
        c=(d+e)//2
        if c**y<<(-x)>=z:e=c
        else:d=c
    assert (e**y<<(-x))>=z
    return F(e,Q)

def decay(t):
    """Upper bound for exp(-t)."""
    assert 0<=t<2**31
    z=up(1/(1+F(t,2**32)))
    for _ in range(32):z=up(z*z)
    return z

def logbounds(x):
    r=F(x-1,x+1)
    v=sum(2*r**i/i for i in range(1,135,2))
    return v,v+2*r**135/(1-r*r)
l,L=logbounds(2)
h,H=logbounds(3)
ul=F(1584962500721156,10**15)
uu=ul+F(1,10**15)
assert ul<h/L<H/l<uu
assert 48200*(2-uu)>20001
fixed=F(494,1000)
for r in range(3):assert sum(F(1,i) for i in range(16,32) if i%3!=r)<fixed

@lru_cache(None)
def price(a,b):
    # w= sum_{j>=1} (3*2^{-b/a})^j
    t=(F(b,a)-uu)*l
    assert t>0
    r=1/(1+t+t*t/2+t**3/6+t**4/24)
    assert 0<r<1
    return up(r/(1-r))

@lru_cache(None)
def probs(a,b,n,h=-1):
    # Fair binary paths. First bit required to be 1. Test bJ_i - ai + h >= 0.
    assert 2*a>b and n>0 and b>a
    v=[0,1]
    lo=1
    for i in range(2,n+1):
        lower=max(1,-((h-i*a)//b))
        v=[0]*lower+[v[j]+v[j-1] for j in range(lower,i)]+[1]
        lo=lower
    # h=-1 is the strict test. Negative distance at time 0 is irrelevant.
    delta=F(2*a-b,2)
    V=F((b-a)**2+a*a,2)
    first=second=0
    for j in range(lo,n+1):
        x=b*j-a*n+h+a
        first+=v[j]*x
        second+=v[j]*x*x
    return up(F(first,2**n)/delta),up((second+V*first/delta)/(2*delta**2*2**n))

@lru_cache(None)
def tails(a,b,N):
    # Upper bounds for sum p_n and sum (n-N) p_n for n>=N
    assert 2*a>b and N>250
    if N<=2100:
        return probs(a,b,N)
    assert 100*a<=63*b
    t=F(2*a-b,b)**2/2
    r=F(a,b)
    G=r/(2*r-1)
    C=F(84,100)*G*(G+F(1,2))/(r*(1-r))
    first=decay(N*t)/isqrt(N)*C/N
    # 1/(1-exp(-t))<=1+1/t
    return up(first*(1+1/t)),up(first*(1+1/t)**2)

@lru_cache(None)
def factors(a,b):
    return (F(2*a-b)/(b-ul*a),F(2*a-b)/(b-uu*a))
pad=F(1,10**9)
LIFT=7
LOOK=9
END=770
UNIT=10**14
@lru_cache(None)
def lifts(a,b):
    """Worst reciprocal sum of admissible high digits, given live margin."""
    d=1<<LOOK
    start=1<<LIFT
    thresholds=[]
    for y in range(d):
        x=y
        w=peak=0
        for _ in range(LOOK):
            bit=x%2
            w+=a-b*bit
            peak=max(peak,w)
            x=(x*3**bit+bit)//2
        thresholds.append(peak)
    hs=sorted(set(thresholds))
    loc={k:j for j,k in enumerate(hs)}
    idx=[loc[k] for k in thresholds]
    count=len(hs)
    best=[0]*count
    for t in {pow(3,j,d) for j in range(d)}:
        data=[((i*t)%d,(UNIT+i-1)//i,i%3) for i in range(start,2*start)]
        for u0 in range(d):
            V=[[0]*count for _ in range(3)]
            for i,w,r in data:
                V[r][idx[(u0+i)%d]]+=w
            x=y=z=0
            for k in range(count):
                x+=V[0][k]
                y+=V[1][k]
                z+=V[2][k]
                score=x+y+z-min(x,y,z)
                if score>best[k]:best[k]=score
    row=[]
    for h0 in range(a*LOOK+1):
        if h0 in loc:last=best[loc[h0]]
        row.append(last)
    assert row[-1]*1000<=470*UNIT
    return row

@lru_cache(None)
def live(a,b,h):
    """One column of rank costs, then cumulative costs, including a Wald tail."""
    c=lifts(a,b)
    v=[0,1]
    m0=300-LIFT
    raw=[]
    for m in range(2,END+1):
        lo=max(1,-((h-m*a)//b))
        v=[0]*lo+[v[j]+v[j-1] for j in range(lo,m)]+[1]
        if m0<=m<END:
            # c is constant after a*LOOK.
            j1=min(m+1,(m*a+a*LOOK-h+b-1)//b)
            value=sum(v[j]*c[b*j-m*a+h] for j in range(lo,j1))
            value+=sum(v[j1:])*c[-1]
            raw.append(value<<(END-m))
    first=sum(v[j]*(b*j-END*a+h+a) for j in range(lo,END+1))
    tail=-((-2*first*c[-1])//(2*a-b))
    suffix=[tail]
    for x in reversed(raw):suffix.append(suffix[-1]+x)
    return raw,suffix[::-1]

def receiver(a,b,R,h):
    i=R-300
    denom=UNIT<<END
    total=live(a,b,h)[1][i]
    if h>=a:
        for j in range(h//a):
            total+=live(a,b,a*(j+1)-1)[0][i+j]-live(a,b,h)[0][i+j]
    return up(F(total,denom))

def term(a,b,R,D,dates,k):
    assert 300<=R<=640 and R+D//a<END+LIFT
    start=R-300
    prefix,tails0=live(a,b,-1)
    A=sum(max(0,dates-k*(j-start))*prefix[j] for j in range(start,len(prefix)))
    A+=dates*tails0[-1]
    p=up(A/(UNIT<<END))
    w=price(a,b)
    assert w<10000 and 3*root2(-b,a)<F(999,1000)
    charges=0
    for i in range(D):
        dw=root2(i+1-D,a)-root2(i-D,a)+F(1,Q)
        charges+=dw*receiver(a,b,R,i)
    return up((p*(w*root2(-D,a)+pad)+dates*charges)/6)


steps=[(5057,253100),(5061,218500),(5064,197850),
       (5067,179311),(5072,154648),(5078,131188),(5084,112665),
       (5090,97775),(5097,83827),(5105,71240),(5114,60160),
       (5125,49792),(5137,41252),(5150,34250),(5165,28178),
       (5180,23572),(5200,19000),(5220,15629),(5240,13082),
       (5265,10685),(5295,8587),(5325,7052),(5360,5727),
       (5400,4626),(5440,3814),(5485,3135),(5535,2573),
       (5590,1584),(5650,1310),(5706,1117),(5730,1042),
       (5770,941),(5810,855),(5850,780),(5890,716),
       (5930,661),(5970,613),(6000,574),(6050,530),
       (6100,491),(6150,459),(6200,433),(6230,422),(6250,414)]

def deficit(R,s0,s,M,E,width):
    # Each jump starts from the current upper bound n on rank.
    n=238000
    loss=0
    assert (E-1)<238000*F(3,100)
    cost=2*width*F(81,100*isqrt(217999))*(1+F(238000,2*(E-1)))*decay(F((E-1)**2,476000))
    while n>=R:
        d=s0 if n==238000 else s
        h=isqrt(d*d*n//1)+1
        if n+1-R<=h:
            loss+=n+1-R
            break
        if loss:
            assert F(M,4)+5<=12060
            t=F(h,n)
            cost+=12060*(1+2*F(21,100)/t**2)*decay(F(h*h,2*n))
        loss+=h
        n=(1+F(1,100)+uu*(n-h)/2)//1
    assert loss<30000 and 1-ul/2<F(21,100)
    return loss,up(cost)

def ladder(R,offset,top):
    L=[]
    for k,n in steps:
        r=F(k,10000)
        if r>=F(*top):break
        n=max(R,n+int((offset-(F(29,10) if k<5550 else 0))/(2*(r-F(1,2))**2)))
        if n<191000:L.append((r.numerator,r.denominator,n))
    return L+[(*top,R)]

@lru_cache(None)
def tight_price(a,b):
    # Period of ceil(b*j/a)-b*j/a.
    s=sum(3**j << (b-(b*j+a-1)//a) for j in range(1,a+1))
    return up(F(s,(1<<b)-3**a))

def upper(R,E,L,M):
    # Clock allowance and exceptional mass
    assert E*L[0][1]<(2*L[0][0]-L[0][1])*218000
    assert 1+uu*(238000+E)/2<191000 and len(L)>=2
    A=E
    cost=0
    last=0
    N=191000
    for i,(a,b,n) in enumerate(L):
        kl,ku=factors(a,b)
        assert R<=n<=191000 and a*43<=27*b
        assert kl>last and price(a,b)<10000 and 2*a>b and 100*a<=63*b
        A+=up((ku-last)*(N-R))
        if i+1<len(L):
            p,q=tails(a,b,n-4)
            dk=factors(*L[i+1][:2])[1]-kl
            cost+=up(M*fixed*(tight_price(a,b)+F(1,1000))/6*
                     ((1+F(1,10**6))*p+dk*(q+p)))
        last=kl
        N=n
    return up(A),up(cost)

def compute(R,whole=False,settle=False):
    t=R-334
    s0=F(17,5)+F(t,140)
    s=F(28,5)+F(t,185)
    d=680+6*t
    offset=F(-5,8)+F(t,28)
    top,D=(27,43),120
    M=((234012-221520+2*d+1)/(2-uu))//1+1
    assert 218000<221520-d<234012+d<238000
    assert 31000<=M<=48200
    fringe=0
    for scale,v,nmin in [(F(1,2),174000,170000),(1,238000,234000)]:
        lam=F(d-1,v)
        assert 0<lam<F(3,100)
        fringe+=up(scale*decay(F((d-1)**2,2*v))*(1+1/lam)*
                   F(81,100*isqrt(nmin))*(1+1/(2*lam)))
    width=234012-221520+2*d
    if whole:
        M,width,fringe=48200,20000,0
    E=isqrt(s0*s0*238000//1)+1
    L=ladder(R,offset,top)
    pos,C=upper(R,E,L,M)
    neg,B=deficit(20 if settle else R,s0,s,M,E,width)
    k=factors(*top)[0]
    zmax=R+(pos+neg)/k+F(1,10**8)
    assert zmax<4000
    T=term(*top,R,D,pos+neg+F(1001,1000),k)
    final=up(M*T)
    bound=1-(C+B+fringe+final+F(1197,1000))/F(43152,10)
    if settle:
        assert tight_price(*top)<138
        dates=pos+neg+2+factors(*top)[1]*(R-20)
        coefficient=up(M*dates*139/(6*F(43152,10)))
        return neg,bound,coefficient
    return pos,neg,C,B,fringe,final,bound


# All entries are strict. R=344 uses Banthia's entire original band.
targets={334:505100,335:522000,340:598500,344:512600,350:716100,360:798900,
         386:918000,406:958600,416:970500,433:983490,448:990000,480:996480,
         512:998630,524:999000,525:999020,565:999540,576:999590,640:999700}

def display(t,places=6):
    unit=10**places
    val=-(-t*unit//1)
    return f"{val//unit}.{val%unit:0{places}d}"

if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    assert (3*2**300+1)**27<2**(43+27*300)
    print("R  A+  L-  transitions  initial+deficit  fringe  terminal  p lower (ppm)")
    for R,p in targets.items():
        pos,neg,C,B,E,Z,lower=compute(R,whole=R==344)
        assert lower>F(p,10**6)
        print(R,display(pos),neg,*map(display,(C,B,E,Z)),p)
    print("All",len(targets),"strict rational inequalities verified.")


# Proposition on finite tests for convergence. Each verified start below
# 2**20 reaches a smaller positive integer within the checked prefix.
bridge={334:(5033,12200000),350:(7150,12800000),386:(9176,13950000),
        416:(9704,15030000),525:(9990,19170000),640:(9997,23940000)}
if __name__=='__main__':
    assert (3*2**20+1)**27<2**(43+27*20)
    assert F(138*2**20,2**20-46)<139
    longest=0
    for x in range(3,1<<20,2):
        y=x
        for j in range(1,2001):
            y=(3*y+1)//2 if y%2 else y//2
            if y<x:break
        assert 0<y<x
        longest=max(longest,j)
    print("All starts below 2**20 by induction. Longest first drop in shortcuts:",longest)
    for R,(p,K) in bridge.items():
        loss,low,cost=compute(R,settle=True)
        assert low>F(p,10000) and cost<K
        print("Convergence",R,"deficit",loss,"constant >",F(p,10000),"coefficient <",K)
    assert F(9704,10000)-15030000*F(312,10**10)>F(1,2)
    assert F(312,10**10)*2**68>9200000000000
    print("Conditional implications at R=416: OK")

