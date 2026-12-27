"""Independent small-input calculations and consistency checks for the experiment."""
from math import fsum, log, pi, log1p, comb
from cmath import exp
from csv import DictReader
from pathlib import Path
import json

root=Path(__file__).resolve().parent
def step(x):
    return (3*x+1)//2 if x%2 else x//2

def direct64():
    a,b=2**64,3**32
    x0=a//b
    out={}
    for g,xs in [('U',range(1,x0+1)), ('H',range(x0+1,(4*a+3*b-1)//(3*b)))]:
        events=[0.,0.,0.,0.]
        weights=0.
        for x in xs:
            n=x
            j=0
            for _ in range(64):
                j+=n%2
                n=step(n)
            w=1. if g=='U' else 1./x
            weights+=w
            for i,flag in enumerate([n%2==1,n%4==3,n in (1,2),j<=28]):
                if flag:events[i]+=w
        out[g]=[v/weights for v in events]
        print('Enumeration at t=64',g,len(xs),*[f'{v:.8f}' for v in out[g]])
    return out

def check_phase():
    rows=list(DictReader((root/'moment.tsv').open(),delimiter='\t'))
    assert list(range(8,26))==[int(r['power']) for r in rows]
    xi=2*pi/log(4/3)
    ph=0j
    steps=[]
    for x in range(1,2**14+1):
        n=x
        offset=0
        s=0
        while n!=1:
            if n%2:
                offset+=log1p(1/(3*n))
            n=step(n)
            s+=1
            assert s<10000
        ph+=exp(-1j*xi*offset)
        steps.append(s)
        if x>=256 and x&(x-1)==0:
            row=rows[x.bit_length()-9]
            assert abs(complex(float(row['all_re']),float(row['all_im']))-ph/x)<2.e-9
            assert int(row['max_time'])==max(steps)
            assert int(row['first_argmax'])==steps.index(max(steps))+1
            assert int(row['hitting_by_center'])==sum(s<=2*log(x)/log(4/3) for s in steps)
    for r in rows:
        n=int(r['first_argmax'])
        for i in range(int(r['max_time'])):
            assert n>1
            n=step(n)
        assert n==1
    print('Verified the phase by direct log corrections through 16384 and all record witnesses.')

def check_tables():
    baseline=direct64()
    html=(root/'critical-experiment.html').read_text()
    payload=json.loads(html.split('type="application/json">')[1].split('</script>')[0])
    records=list(DictReader((root/'summary.tsv').open(),delimiter='\t'))
    assert len(records)==22
    assert sum(int(r['draws']) for r in records)==20138000
    for r in records:
        g=r['design']
        t=int(r['time'])
        raw=payload[str(t)][g]
        assert int(r['draws'])==raw['n']
        assert raw['sum']==sum(raw['w'])
        j0=raw['start']
        emp=fsum(w for j,w in enumerate(raw['w'],j0) if 2*j<=t and (t-2*j)**2>=t)/raw['sum']
        assert abs(emp-float(r['p_left']))<2.e-10
        if t<=4096:
            probs=[comb(t,j)/(2**t) for j in range(t+1)]
            left=fsum(probs[j] for j in range(t//2) if (t-2*j)**2>=t)
            assert abs(left-float(r['bin_left']))<2.e-10
            a=[0. for _ in probs]
            for j,w in enumerate(raw['w'],j0):
                a[j]=w/raw['sum']
            assert abs(fsum(abs(p-z) for p,z in zip(probs,a))/2-float(r['empirical_tv']))<2.e-10
        if t==64:
            for exact,field in zip(baseline[g],['p_odd','p_three_mod_four','p_cycle','p_left']):
                assert abs(exact-float(r[field]))<.003
    print('All 22 rows and 20138000 draws checked. Exact binomial comparisons through t=4096.')

if __name__=='__main__':
    check_phase()
    check_tables()
