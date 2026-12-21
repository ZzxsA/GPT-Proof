"""Check module distances, symbolic evaluation propagation and return schedules.
This tests whole small graphs and samples only a few subsets on larger ones.
Sampling checks structure and coding; it does NOT certify a routing lower bound.
"""
from collections import defaultdict,deque,Counter
from itertools import combinations
from random import Random
from math import comb

class Example:
    def __init__(self,t,k,boost=(),windows=None,sampled=False,seed=721):
        self.t=t
        self.k=k
        self.rng=Random(seed)
        self.g=[set()]
        self.plan=defaultdict(list)
        self.ent={}
        self.boost=set(boost)
        self.sampled=sampled
        self.w=windows or [min(k,t-i) for i in range(1,t)]
        self.m={t:k}
        self.gsize={}
        for i in range(t-1,0,-1):
            m=self.m[i+1]
            if i not in self.boost:
                self.m[i]=m+1 if sampled else comb(k,self.w[i-1])*(m-1)+1
            else:
                assert sampled
                self.gsize[i]=m+1
                self.m[i]=k+1+2*self.gsize[i]
        if not sampled and self.m[1]>1000: raise ValueError("too large for explicit construction")
        self.term=[]
        self.records=[]
        self.build(1,[0]*self.m[1])

    def new(self,n):
        start=len(self.g)
        self.g.extend(set() for _ in range(n))
        return list(range(start,start+n))

    def edge(self,a,b):
        assert a!=b
        self.g[a].add(b)
        self.g[b].add(a)

    def subsets(self,ports,m):
        if not self.sampled: return combinations(ports,m)
        return [ports[:m],ports[-m:]]

    def send(self,t,a,b,val):
        self.edge(a,b)
        self.plan[t].append((a,b,val))

    def deliver(self,t,src,dst):
        for p,a in enumerate(src[:self.k]):
            for b in dst: self.send(t,a,b,('original',p))

    def clique(self,t,row):
        for a,b in combinations(row,2):
            self.send(t,a,b,self.ent[a])
            self.send(t,b,a,self.ent[b])

    def module(self,i,Q,z=None):
        L=self.t-i
        k=self.k
        if L==1:
            if z is None: self.clique(i+1,Q)
            else:
                for q in Q: self.send(i+1,q,z,self.ent[q])
            return
        r=L//2
        priv=r if L%2 else r-1
        arms={}
        for q in Q:
            arm=[[q]]
            for j in range(1,priv+1):
                row=self.new(k)
                for b in row:
                    self.ent[b]=self.ent[q]
                    for a in arm[-1]:
                        self.edge(a,b)
                    self.send(i+j,arm[-1][0],b,self.ent[q])
                arm.append(row)
            arms[q]=arm
        if L%2:
            self.clique(i+r+1,[b for q in Q for b in arms[q][-1]])
        if L%2==0 or z is not None:
            hub=self.new(k)
            for q in Q:
                for b in hub:
                    for a in arms[q][-1]: self.edge(a,b)
                    self.send(i+priv+1,arms[q][-1][0],b,self.ent[q])
        if z is not None:
            prev=hub
            for j in range(1,r+1):
                dst=[z] if j==r else self.new(k)
                self.deliver(i+L-r+j,prev,dst)
                prev=dst
        for q in Q:
            arm=arms[q]
            if not L%2: arm.append(hub)
            for j in range(r,0,-1):
                self.deliver(i+L-j+1,arm[j],arm[j-1])

    def build(self,i,parents):
        if i==self.t:
            z=self.new(1)[0]
            self.term.append(z)
            for a in parents: self.send(i,a,z,self.ent[a])
            return
        lo=len(self.g)
        ports=self.new(self.m[i])
        assert len(parents)==len(ports)
        for a,p in zip(parents,ports):
            self.ent[p]=('eval',p) if a==0 else self.ent[a]
            self.send(i,a,p,self.ent[p])
        assert len(set(self.ent[p] for p in ports))==len(ports)
        if i not in self.boost:
            Q=ports
            groups=[(ports,None)]
        else:
            Q=ports[:self.k+1]
            rest=ports[len(Q):]
            h=self.gsize[i]
            groups=list(zip([rest[:h],rest[h:]],self.subsets(Q,self.k)))
        self.module(i,Q)
        for group,W in groups:
            if W is not None:
                for z in group: self.module(i,W,z)
            for S in self.subsets(group,self.m[i+1]): self.build(i+1,S)
        self.records.append((lo,len(self.g),i,Q,groups))

    def distances(self,v,lo,hi,maxdist):
        d={v:0}
        todo=deque([v])
        while todo:
            a=todo.popleft()
            if d[a]>=maxdist: continue
            for b in self.g[a]:
                if lo<=b<hi and b not in d:
                    d[b]=d[a]+1
                    todo.append(b)
        return d

    def check(self):
        known=[set() for _ in self.g]
        original={('original',i) for i in range(self.k)}
        known[0]=original.copy()
        for j in range(1,self.t+1):
            busy=set()
            for a,b,p in self.plan[j]:
                assert b in self.g[a] and (a,b) not in busy
                busy.add((a,b))
                assert p in known[a] or a==0
            touched=set()
            for a,b,p in self.plan[j]:
                known[b].add(p)
                touched.add(b)
            for b in touched:
                if sum(tag=='eval' for tag,_ in known[b])>=self.k:
                    known[b]|=original
        assert all(original<=row for row in known)
        dd=self.distances(0,0,len(self.g),self.t)
        assert len(dd)==len(self.g) and all(dd[v]==self.t for v in self.term)
        checks=0
        for lo,hi,i,Q,groups in self.records:
            L=self.t-i
            main=set(z for group,W in groups if W is not None for z in group)
            for p in Q:
                d=self.distances(p,lo,hi,L)
                for q in Q:
                    if p!=q: assert d.get(q,L+1)>=L
                for group,W in groups:
                    if W is None: continue
                    for z in group:
                        assert d.get(z,L+1)>=L+(p not in W)
                checks+=1
            for z in main:
                d=self.distances(z,lo,hi,L)
                assert main.intersection(d)=={z}
                checks+=1
        return len(self.g),checks

    def random_routing(self,seed):
        # Every transmission chooses a random prior packet. Confirm that some
        # terminal misses a packet up to the strict lower-bound deadline.
        assert not self.sampled
        rng=Random(seed)
        state=[set() for _ in self.g]
        state[0]=set(range(self.k))
        for _ in range(sum(self.w)+self.t-1):
            nxt=[row.copy() for row in state]
            for a,row in enumerate(state):
                if row:
                    for b in self.g[a]: nxt[b].add(rng.choice(sorted(row)))
            state=nxt
        assert any(len(state[v])<self.k for v in self.term)

if __name__=='__main__':
    for t,k,w in [(2,2,[1]),(3,2,[1,0]),(3,3,[2,0]),(4,2,[0,1,0]),(5,3,[0,2,0,0])]:
        e=Example(t,k,windows=w)
        print('Full',t,k,w,e.check(),flush=True)
        for seed in range(50): e.random_routing(seed)
    for t in range(2,8):
        for boosted in [[],[1],[t-1],list(range(1,t)) if t<6 else [2,4]]:
            e=Example(t,4,boost=boosted,sampled=True)
            print('Sampled',t,boosted,e.check(),flush=True)
