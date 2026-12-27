"""Independent finite checks for peaks.tex. ChatGPT (OpenAI), thanks to ZzxsA."""
from decimal import Decimal, getcontext
from itertools import product
from math import comb


def psi(z,g):
    assert ((z<<g)-1)%3==0
    return ((z<<g)-1)//3


def numbers():
    getcontext().prec=60
    l2,l3=Decimal(2).ln(),Decimal(3).ln()
    ell=2*l2-l3
    K=l3/ell
    A=(K+1)*l3
    print('K',K,'A',A)
    for b in (Decimal(1),Decimal(4)/3):
        H=b*b.ln()-((b-1)*(b-1).ln() if b>1 else 0)
        L=l3-b*l2; D=A+b*l2
        print('b',b)
        print('peak',1+L/D,'E',(A+H)/D)
        print('time',b/D,'glide',(b+2*L/ell)/D)
        if b>1: assert abs((A+H)/D-(1-L/D))<Decimal('1e-54')


def transients():
    for z in range(1,3**5):
        if z%3:
            for a in [1,2]:
                options=[g for g in range(1,19) if ((1<<g)-(z<<19)+3+9*a)%27==0]
                assert len(options)==1
                g=options[0]
                y=psi(z,19-g)
                assert y%3 and psi(y,g)%3==a
    print('two-gap completions passed')


def paths(z,h,terminal):
    trit=[1+(i%2) for i in h]+[terminal]
    assert z%3==trit[0]
    costs=[]
    for i,k in enumerate(h):
        alts=[psi(z,k+j) for j in [0,2,4]]
        assert len({y%3 for y in alts})==3
        j=next(j for j,y in enumerate(alts) if y%3==trit[i+1])
        z=alts[j]
        costs.append(j)
    return tuple(costs)


def ternary():
    count=0
    for m in range(1,5):
        n=4*m
        D=3**m
        for h in product([1,2,3],repeat=m):
            a=1+h[0]%2
            for terminal in (1,2):
                for w in [0,1,D//2,D-1]:
                    costs=[paths(a+3*(w+(t<<(2*n))),h,terminal) for t in range(D)]
                    assert len(set(costs))==D
                    for i in range(m):
                        seen=set()
                        for t in range(D):
                            key=(t%3**(i+1),costs[t][:i+1])
                            seen.add(key)
                        assert len(seen)==3**(i+1)
                    count+=D
    print('lift/correction triangular permutations',count)


def finite_parity():
    checks=0
    for r in range(1,15):
        D=2**r
        words=set()
        for x in range(D,2*D):
            y=x
            k=0
            bit=0
            for j in range(r):
                bit=bit*2+y%2
                k+=y%2
                y=(3*y+1)//2 if y%2 else y//2
                assert y*2**(j+1)<=3**k*(x+2**(j+1))
                checks+=1
            words.add(bit)
        assert len(words)==D
    print('parity affine bounds',checks)


if __name__=='__main__':
    numbers()
    transients()
    ternary()
    finite_parity()
