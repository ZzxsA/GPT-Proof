#!/usr/bin/env python3
"""Exact integer checks for the refined persistence screen and coincidence intervals.

This is an independent implementation of the displayed finite enumeration,
not the authors' original supplement. No floating-point rank or time claims.
Python 3.10+; use --threshold-max 1000000000 for the complete refined screen.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import isqrt, prod, gcd, lcm

@lru_cache(None)
def partitions(n, cap=None):
    if not n:
        return ((),)
    cap = n if cap is None else min(n, cap)
    return tuple((a,)+tail for a in range(cap,0,-1)
                 for tail in partitions(n-a,a))

def primes_to(n):
    isprime = bytearray(b'\1')*(n+1)
    isprime[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if isprime[p]:
            isprime[p*p:n+1:p] = b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if isprime[p]]

def screen(limit, refined=True):
    bound=isqrt(limit)
    powers=[]
    for p in primes_to(bound):
        r=p
        while r<=bound:
            powers.append((r,p))
            r*=p
    powers.sort()
    return [(r,s,p,q) for i,(r,p) in enumerate(powers)
            if r*r<bound
            for s,q in powers[i+1:] if r*s<=bound and p!=q
            and ((p-1)*q**3*(s-r)<(q*q-q+1)*r and (r,s)!=(27,32) if refined else (p-1)*q*(s-r)<r)]

def factors(n):
    out={}
    for p in range(2,isqrt(n)+1):
        if p*p>n: break
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
    if n>1: out[n]=out.get(n,0)+1
    return out

@lru_cache(None)
def pairs_for_prime(p,a,r,s):
    levels=[p**i for i in range(1,a+1)]
    ps=[z+(0,)*(a-len(z)) for z in partitions(a)]
    out=[]
    for A in ps:
        for B in ps:
            if all((x==y if l<r else x<y if l==r else
                    x<=y if l<s else x>y if l==s else True)
                   for l,x,y in zip(levels,A,B)):
                out.append((tuple(p**x for x in A),tuple(p**y for y in B)))
    return tuple(out)

def orders_and_pairs(limit):
    for r,s,p,q in screen(limit):
        base=(r*s)**2
        base_factors=factors(base)
        for j in range(1,limit//base+1):
            N=base*j
            fs=dict(base_factors)
            for z,a in factors(j).items(): fs[z]=fs.get(z,0)+a
            prime_list=sorted(fs)
            levels=sorted((p**i,jj,i-1) for jj,p in enumerate(prime_list)
                          for i in range(1,fs[p]+1))
            opts=[pairs_for_prime(p,fs[p],r,s) for p in prime_list]
            weights=[N//x[0]-N//y[0] for x,y in zip(levels,levels[1:])]
            T=max((prod(q**fs[q] for q in prime_list
                       if q<=p**(fs[p]//2))//p
                       for p in prime_list if fs[p]>=2),default=0)
            yield N,r,s,T,levels,weights,opts

def columns(levels,weights,choices,r):
    h=g=1; coeff={}; first=None
    for (level,j,i),weight in zip(levels,weights):
        a,b=choices[j]; h*=a[i];g*=b[i]
        if level==r: first=h
        if h!=g:
            coeff[h]=coeff.get(h,0)+weight
            coeff[g]=coeff.get(g,0)-weight
    return first,tuple((d,w) for d,w in coeff.items() if w)

def eval_at(t,coeff):
    return sum(w*(t//d) for d,w in coeff)

def zeros(N,first,coeff):
    A=eval_at(N-1,coeff)
    assert A!=0
    P=sum(w for d,w in coeff if (w>0)==(A>0))
    end=min(N,(N*abs(P)+abs(A)-1)//abs(A))
    start=first; found=[]
    while start<end:
        stop=min(end,*(d*(1+start//d) for d,w in coeff))
        if not eval_at(start,coeff):
            if found and found[-1][1]==start:
                found[-1]=(found[-1][0],stop)
            else:
                found.append((start,stop))
        start=stop
    return found

def check_threshold(limit):
    counts={}; collisions=[]
    for N,r,s,T,levels,weights,opts in orders_and_pairs(limit):
        row=counts.setdefault((r,s),[0,0,0]);row[0]+=1
        for choice in product(*opts):
            _,coeff=columns(levels,weights,choice,r)
            diff=eval_at(T,coeff)
            row[1]+=1; row[2]=max(row[2],abs(diff))
            if not diff: collisions.append((N,r,s))
    print('threshold (orders,pairs,max |difference|):',counts)
    print('threshold coincidences:',collisions[:20],len(collisions))
    assert not collisions
    if limit==10**9:
        assert counts=={(8,9):[192901,2828681,10725826497360],
                       (125,128):[3,4,8897600]}
    return counts

@lru_cache(None)
def heights(p,a):
    return tuple(tuple(p**v for v in z+(0,)*(a-len(z))) for z in partitions(a))

def check_weak(limit):
    orders=sorted({N for r,s,p,q in screen(limit,False)
                   for N in range((r*s)**2,limit+1,(r*s)**2)})
    ntypes=0; collisions=[]
    for N in orders:
        fs=factors(N); ps=sorted(fs)
        levels=sorted((p**i,j,i-1) for j,p in enumerate(ps) for i in range(1,fs[p]+1))
        weights=[(j,i,N//r-N//s) for (r,j,i),(s,_,_) in zip(levels,levels[1:])]
        T=max((prod(q**fs[q] for q in ps if q<=p**(fs[p]//2))//p
               for p in ps if fs[p]>=2),default=0)
        seen=set()
        for zs in product(*(heights(p,fs[p]) for p in ps)):
            h=1; total=0
            for j,i,w in weights:
                h*=zs[j][i]
                if h>T: break
                total+=w*(T//h)
            ntypes+=1
            if total in seen: collisions.append((N,total))
            seen.add(total)
    print('weak screen:',len(orders),ntypes,'collisions',len(collisions),collisions[:10])
    assert not collisions
    if limit==10**9:
        assert (len(orders),ntypes)==(195064,24627671)

def check_returns(limit,at_threshold):
    orders=total_pairs=0; hits=[]
    for N,r,s,T,levels,weights,opts in orders_and_pairs(limit):
        orders+=1
        for choice in product(*opts):
            first,coeff=columns(levels,weights,choice,r)
            total_pairs+=1
            z=zeros(N,T if at_threshold else first,coeff)
            if z: hits.append((N,z))
    print('returns',limit,'threshold' if at_threshold else 'first separation',
          orders,total_pairs,hits)
    if at_threshold and limit==2706048:
        assert (orders,total_pairs,hits)==(522,4920,[(2706048,[(50976,51840)])])
    if not at_threshold and limit==186624:
        assert (orders,total_pairs)==(36,207)
        assert sorted(hits)==[(186624,[(11232,12960)]),(186624,[(50976,51840)])]

def check_small_prefixes():
    """Compare analytic optimal prefix costs to exact path DP, fixing first label to zero."""
    cnt=total=1  # trivial group: one type, one output, one read
    for N in range(2,17):
        fs=factors(N); ps=sorted(fs)
        lev=sorted((p**i,j,i-1) for j,p in enumerate(ps) for i in range(1,fs[p]+1))
        levels=[r for r,j,i in lev]
        for cols in product(*(partitions(fs[p]) for p in ps)):
            dims=[]
            for p,c in zip(ps,cols):
                cc=c+(0,)
                dims.extend(p**(i+1) for i in range(len(c)) for _ in range(cc[i]-cc[i+1]))
            points=list(product(*(range(d) for d in dims)))
            assert len(points)==N
            savings=[[0]*N for _ in range(N)]
            for i,x in enumerate(points):
                for j,y in enumerate(points):
                    if i!=j:
                        order=lcm(*(d//gcd(d,a-b) for a,b,d in zip(x,y,dims)))
                        savings[i][j]=N//order
            # Translation fixes first vertex at identity without changing read costs.
            dp=[{} for _ in range(1<<N)]
            dp[1][0]=0; best=[0]*(N+1)
            for mask in range(1,1<<N,2):
                k=mask.bit_count()
                for last,value in dp[mask].items():
                    best[k]=max(best[k],value)
                    unused=((1<<N)-1)^mask
                    while unused:
                        flag=unused&-unused; unused-=flag; nxt=flag.bit_length()-1
                        target=dp[mask|flag]
                        target[nxt]=max(target.get(nxt,-1),value+savings[last][nxt])
            h=1; hs=[1]
            for r,j,i in lev:
                p=ps[j]; h*=p**(cols[j][i] if i<len(cols[j]) else 0);hs.append(h)
            for k in range(1,N+1):
                t=k-1
                saved=sum((N//r)*(t//a-t//b) for r,a,b in zip(levels,hs,hs[1:]))
                for eta in (0,1):
                    assert N*k-eta*t-best[k]==N*k-eta*t-saved
            cnt+=1; total+=N
    print('small prefix DP:',cnt,total,2*total)
    assert (cnt,total)==(25,241)

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--threshold-max',type=int,default=2706048)
    p.add_argument('--skip-returns',action='store_true')
    p.add_argument('--weak',action='store_true',help='enumerate all types on the weaker screen')
    p.add_argument('--small-prefixes',action='store_true')
    args=p.parse_args()
    if args.small_prefixes: check_small_prefixes()
    if not args.skip_returns:
        check_returns(186624,False)
        check_returns(2706048,True)
    if args.weak: check_weak(args.threshold_max)
    else: check_threshold(args.threshold_max)
