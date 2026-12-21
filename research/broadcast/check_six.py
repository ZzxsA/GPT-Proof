"""Symbolic replay of the two schedules in compact-six.md.
Use one H-subset, one A-subset and every terminal of the selected Q clique.
The full graph is much too large to instantiate. Also check the three exact
pigeonhole counts, the overall size, and the missing-group recurrence.
"""
from itertools import combinations, permutations
from collections import defaultdict
from math import comb, factorial

def test():
    n = 20 + comb(19,4)*(101*5 + comb(101,11)*(11 + comb(11,6)))
    assert n == 291392540305082091320
    assert 19 > 6*(4-1) and 101 > comb(5,2)*(11-1) and 11 > 2*(6-1)
    edges = set()
    coding, routing = defaultdict(list), defaultdict(list)
    vertices = {0}
    def group(m):
        a = len(vertices)
        vertices.update(range(a,a+m))
        return list(range(a,a+m))
    def send(plan,r,a,b,x):
        assert a != b and a in vertices and b in vertices
        edges.add((a,b))
        edges.add((b,a))
        plan[r].append((a,b,x))
    H = group(19)
    U = H[:4]
    A = group(101)
    M = A[:11]
    Q = group(11)
    for v in H+A:
        send(coding,1,0,v,v)
    for j,v in enumerate(H):
        send(routing,1,0,v,j%6)
    for a,b in permutations(H,2):
        send(coding,2,a,b,a)
        send(routing,2,a,b,H.index(a)%6)
    for a in A:
        send(coding,2,0,a,0)
        send(routing,1,0,a,0)
        send(routing,2,0,a,1)
        P=group(4)
        for j,p in enumerate(P):
            send(coding,2,a,p,a)
            send(coding,3,a,p,0)
            send(coding,2,U[j],p,U[j])
            send(routing,2,a,p,0)
            send(routing,3,a,p,1)
            send(routing,3,U[j],p,j+2)
            for v in P+[a]:
                if v!=p:
                    send(coding,3,p,v,U[j])
                    send(routing,4,p,v,j+2)
    for j,u in enumerate(Q):
        send(coding,2,M[j],u,M[j])
        send(routing,5,M[j],u,j%6)
        for v in Q:
            if v!=u:
                send(coding,3,u,v,M[j])
                send(routing,6,u,v,j%6)
    for W in combinations(Q,6):
        z=group(1)[0]
        for j,u in enumerate(W):
            send(coding,3,u,z,M[Q.index(u)])
            send(routing,7,u,z,j)
    for name,plan,deadline in [('eval',coding,3),('token',routing,7)]:
        state=[set() for _ in vertices]
        volume=0
        for r in range(1,deadline+1):
            busy=set()
            for a,b,x in plan[r]:
                assert (a,b) in edges and (a,b) not in busy
                assert a==0 or x in state[a]
                busy.add((a,b))
                volume+=1
            for a,b,x in plan[r]:
                state[b].add(x)
        assert all(len(row)>=6 for row in state[1:])
        print(name, 'sampled vertices',len(vertices),'transmissions',volume)
    print('Full size by formula:',n)
    for t in range(2,201):
        k=2**(t-1)*factorial(t-1)
        m=2**(t-1)*k
        absent=k
        b=0
        for L in range(t-1,0,-1):
            assert absent%(2*L)==0 and m%2==0
            absent//=2*L
            m//=2
            b+=L+1
        assert m==k and absent==1 and b+1==t*(t+1)//2
    print('Missing-class parameter check 2 <= t <= 200 passed')

if __name__=='__main__':
    test()
