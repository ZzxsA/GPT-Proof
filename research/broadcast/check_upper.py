"""Independent executable construction of the O(T^2) routing bound.
Uses only Python standard library. Run without -O. Vertex 0 is the source.
Arc = (step, tail, head, copy), with copies for storage only.
"""
from collections import defaultdict, Counter, deque
from random import Random
from itertools import combinations
from verify import graph

def time_paths(g,T,k,v,rng):
    # Unit augmentations on the time expansion. Store physical arcs implicitly.
    n=len(g)
    def at(j,u): return j*n+u
    target=at(T,v)
    adj=[{} for _ in range(n*(T+1))]
    for j in range(T):
        for u,row in enumerate(g):
            a=at(j,u)
            for w in row|{u}:
                b=at(j+1,w)
                adj[a][b]=k if u==w else 1
                adj[b][a]=0
    for _ in range(k):
        pred={0:None}
        todo=deque([0])
        while todo and target not in pred:
            a=todo.popleft()
            opts=[b for b,c in adj[a].items() if c and b not in pred]
            rng.shuffle(opts)
            for b in opts:
                pred[b]=a
                todo.append(b)
        if target not in pred: return None
        b=target
        while b:
            a=pred[b]
            adj[a][b]-=1
            adj[b][a]+=1
            b=a
    paths=[]
    used=set()
    for _ in range(k):
        b=target
        reverse=[]
        for j in range(T,0,-1):
            a=rng.choice([a for a,c in adj[b].items() if a<b and c])
            adj[b][a]-=1
            tag=rng.randrange(k) if a%n==b%n else 0
            while (j,a%n,b%n,tag) in used:
                assert a%n==b%n
                tag=(tag+1)%k
            arc=(j,a%n,b%n,tag)
            reverse.append(arc)
            used.add(arc)
            b=a
        assert b==0
        paths.append(tuple(reversed(reverse)))
    assert len(used)==T*k
    return paths

def plan(paths,T,k,q,stats):
    # In this program a path id is a pair (target, ordinal).
    original={(v,i):p for v in paths for i,p in enumerate(paths[v])}
    left=list(paths)
    entry={}
    owner={}
    fresh=defaultdict(set)
    prior={}
    groups=[]
    delivery={}
    used=set()
    def start(p):
        return next((a for a in reversed(original[p]) if a in owner),original[p][0])
    stages=0
    while left:
        stages+=1
        assert stages<=2*T-2
        before={p:start(p) for p in original if p[0] in left}
        for first in (True,False):
            jobs={}
            demand=(T-1)*q if first else q
            for v in left.copy():
                options=[]
                for j in range(k):
                    p=(v,j)
                    e=start(p)
                    if before[p]==e and (e not in used)==first:
                        options.append(p)
                if len(options)<demand: continue
                chosen=options[:demand]
                left.remove(v)
                jobs[v]=chosen
                for p in chosen:
                    e=before[p]
                    entry[p]=e
                    used.add(e)
                    if first:
                        res=owner[e] if e in owner else e
                        fresh[v].add((res,p))
                    for a in original[p][e[0]:]:
                        assert a not in owner
                        owner[a]=p
            if not jobs: continue
            current={entry[p]:p for ps in jobs.values() for p in ps}
            if not first:
                for e in current:
                    assert e in prior
                    delivery[(len(groups),e)]=prior[e]
            prior.update(current)
            groups.append((stages,first,jobs))
    stats['stages']+=stages
    stats['max_stages']=max(stats['max_stages'],stages)
    stats['primary']+=len(fresh)
    stats['secondary']+=len(paths)-len(fresh)
    assert len(set(delivery.values()))==len(delivery)
    # Hall matching via augmenting paths
    assigned={}
    def augment(slot,seen):
        for r,p in sorted(fresh[slot[0]]):
            if r in seen: continue
            seen.add(r)
            if r not in assigned or augment(assigned[r][0],seen):
                assigned[r]=(slot,p)
                return True
        return False
    for v in fresh:
        for l in range(q):
            assert augment((v,l),set())
    dispatch=defaultdict(list)
    for r,((v,l),p) in assigned.items():
        dispatch[v].append((r,l,p))
        stats['interior_supply']+=len(r)==2
        stats['dual_service']+=r in set(delivery.values())
    suffix={p:original[p][e[0]:] for p,e in entry.items()}
    return groups,entry,suffix,delivery,dispatch

def local_color(sets,batch,stats):
    # Exhaustive single-site potential improvement, followed by greedy supply.
    incident=defaultdict(list)
    for v,row in sets.items():
        for e in row: incident[e].append(v)
    color={e:batch[0] for e in incident}
    while True:
        C={v:{color[e] for e in row} for v,row in sets.items()}
        for e,vs in incident.items():
            cost=sum(all(color[f]!=color[e] for f in sets[v] if e!=f) for v in vs)
            better=next((c for c in batch if sum(c not in C[v] for v in vs)>cost),None)
            if better is not None:
                color[e]=better
                break
        else: break
    back={}
    extra={}
    for v,row in sets.items():
        spare=set(row)-set({color[e]:e for e in row}.values())
        for c in set(batch)-C[v]:
            e=spare.pop()
            w=next(w for w in incident[e] if c in C[w] and (w,e) not in back)
            back[w,e]=c
            extra[v,e]=c
    stats['color_repairs']+=len(back)
    return color,back,extra

def construct(paths,T,k,q,stats):
    groups,entry,suffix,delivery,dispatch=plan(paths,T,k,q,stats)
    batches=[list(range(i,min(k,i+q))) for i in range(0,k,q)]
    assert len(groups)<=4*T
    for wave in range(len(batches)+groups[-1][0]-1):
        rounds=[[] for _ in range(6*T)]
        def play(phase,seg,c,reverse=False):
            for j,u,v,_ in seg:
                if u==v: continue
                if reverse:
                    rounds[phase*T+T-j].append((v,u,c))
                else:
                    rounds[phase*T+j-1].append((u,v,c))
        for j,(stage,first,jobs) in enumerate(groups):
            b=wave-stage+1
            if not 0<=b<len(batches): continue
            batch=batches[b]
            if first:
                for v in jobs:
                    for r,l,p in dispatch[v]:
                        c=batch[l%len(batch)]
                        e=entry[p]
                        if e[0]==1:
                            assert r==e and e[1]==0
                            if e[2]!=0: rounds[T-1].append((0,e[2],c))
                        else:
                            assert e in suffix[r]
                            play(0,[a for a in suffix[r] if a[0]>e[0]],c,True)
                        play(1,suffix[p],c)
            else:
                rows={v:{entry[p]:p for p in ps} for v,ps in jobs.items()}
                colors,back,extra=local_color(rows,batch,stats)
                for e,c in colors.items():
                    donor=delivery[j,e]
                    assert entry[donor]==e
                    play(2,suffix[donor],c,True)
                for v,row in rows.items():
                    for e,p in row.items(): play(3,suffix[p],colors[e])
                for (v,e),c in back.items(): play(4,suffix[rows[v][e]],c,True)
                for (v,e),c in extra.items(): play(5,suffix[rows[v][e]],c)
        yield from rounds

def independent_replay(g,k,paths,rounds,stats):
    known=[set(range(k))]+[set() for _ in g[1:]]
    for step in rounds:
        busy=set()
        for u,v,c in step:
            assert v in g[u] and (u,v) not in busy and c in known[u],(u,v,c)
            busy.add((u,v))
        for u,v,c in step: known[v].add(c)
        stats['transmissions']+=len(step)
    assert all(len(known[v])==k for v in paths)
    stats['passes']+=1

def random_trials(num,seed=781):
    rng=Random(seed)
    stats=Counter()
    for _ in range(num):
        n=rng.randrange(8,23)
        density=rng.uniform(.45,1.)
        g=graph(n,[e for e in combinations(range(n),2) if rng.random()<density])
        T=rng.randint(2,5)
        k=rng.randint(2*T,min(30,(n-1)*(T-1)+1))
        paths={}
        for v in range(1,n):
            R=time_paths(g,T,k,v,rng)
            if R is None: break
            paths[v]=R
        if len(paths)!=n-1: continue
        q=k//(2*T)
        independent_replay(g,k,paths,construct(paths,T,k,q,stats),stats)
    return stats

def stress(T=8,q=4,seed=718,broadcast=False):
    """Successively branch k parallel trunks. Require only the leaf targets.
    Private branches separate after each upcoming bottleneck. The time-expanded
    proof is valid for any subset of targets with the specified paths.
    """
    k=2*T*q
    rng=Random(seed)
    paths={}
    edges=set()
    next_id=1
    def new():
        nonlocal next_id
        next_id+=1
        return next_id-1
    trunk=[[0]+[new() for j in range(T-1)] for _ in range(k)]
    for depth in [*range(2,T),1]:
        for h in range(2*T+5):
            v=new()
            paths[v]=[]
            for x in trunk:
                seq=x[:depth+1]+[new() for _ in range(T-depth-1)]+[v]
                path=[]
                for j,(a,b) in enumerate(zip(seq,seq[1:]),1):
                    edges.add((a,b))
                    path.append((j,a,b,0))
                paths[v].append(tuple(path))
            rng.shuffle(paths[v])
    if broadcast:
        # Force a genuine broadcast certificate with k >= 4*T*T.
        # T is a feasible deadline, not necessarily minimal.
        # Every auxiliary vertex receives its own k disjoint paths through
        # a new clique. The old paths to the designated targets are unchanged.
        aux=[v for v in range(1,next_id) if v not in paths]
        helpers=[new() for _ in range(k)]
        for h in helpers:
            edges.add((0,h))
        for v in aux+helpers:
            paths[v]=[]
            for h in helpers:
                if h!=v: edges.add((h,v))
                walk=[0,h]+[v]*(T-1)
                i=len(paths[v])
                a=tuple((j,x,y,i if x==y else 0)
                        for j,(x,y) in enumerate(zip(walk,walk[1:]),1))
                paths[v].append(a)
        assert set(paths)==set(range(1,next_id))
        assert k>=4*T*T
    g=graph(next_id,edges)
    stats=Counter()
    if broadcast:
        stats['vertices']=len(g)
        stats['packets']=k
    for v, ps in paths.items():
        assert len(ps)==k
        assert len({a for p in ps for a in p})==T*k
        for p in ps:
            assert len(p)==T and p[0][1]==0 and p[-1][2]==v
            assert all(a[2]==b[1] for a,b in zip(p,p[1:]))
            assert all(j==u and (x==y or y in g[x]) 
                       for u,(j,x,y,z) in enumerate(p,1))
    
    independent_replay(g,k,paths,construct(paths,T,k,q,stats),stats)
    return stats

if __name__=='__main__':
    print('Branching stress:',stress(),flush=True)
    print('Large-batch stress:',stress(5,10),flush=True)
    print('Large-k broadcast:',stress(4,8,broadcast=True),flush=True)
    print('Random broadcast:',random_trials(450))
