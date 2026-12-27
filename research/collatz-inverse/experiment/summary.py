"""Critical-time experiment. ChatGPT (OpenAI). Thanks to ZzxsA."""
from pathlib import Path
from math import sqrt, pi, log, fsum, isqrt
from cmath import exp as cexp
from functools import lru_cache
import csv

ROOT = Path(__file__).resolve().parent
SCHEDULE = {64:500000,128:500000,256:500000,512:500000,1024:750000,
            2048:750000,4096:750000,8192:600000,16384:120000,32768:48000,65536:16500}
Q = 2**32
fields = ('time design draws p_odd p_three_mod_four p_cycle p_left '
          'bin_left empirical_tv split_excess split_radius95 event_radius95 '
          'cycle_phase_re cycle_phase_im cycle_phase_abs').split()


@lru_cache(None)
def binomial(t):
    """Generate Bin(t,1/2) by ratios to the central cell."""
    assert t%2==0
    a = [0.]*(t+1)
    j = t//2
    a[j] = 1.
    while j and a[j]:
        a[j-1] = a[t-j+1] = a[j]*j/(t-j+1)
        j -= 1
    s = fsum(a)
    return [v/s for v in a]


def read(t):
    data = {(g,b): {} for g in 'UH' for b in (0,1)}
    with (ROOT/'trials'/f'{t}.tsv').open() as fp:
        for line in fp:
            tt, design, batch, j, n, w, sq, odd, both, cycle = line.split()
            assert int(tt)==t
            batch, j, n, w, sq, odd, both, cycle = map(int,(batch,j,n,w,sq,odd,both,cycle))
            vals = data[design,batch]
            assert 0<=j<=t and j not in vals and n>0
            assert 0<=both<=odd<=w and 0<=cycle<=w-both
            assert .749*n*Q<=w<=n*Q and .749*w-2*n<=sq<=w+2*n
            assert sq+2*n>=w*w/(n*Q)
            if design=='U':
                assert w==sq==n*Q and odd%Q==both%Q==cycle%Q==0
            vals[j] = (n,w,sq,odd,both,cycle)
    for group in data.values():
        assert sum(r[0] for r in group.values())==SCHEDULE[t]
    return data

def stats(t,g,data):
    B = binomial(t)
    jmax = (t-isqrt(t-1)-1)//2
    assert (t-2*jmax)**2>=t and (t-2*(jmax+1))**2<t
    nb = SCHEDULE[t]
    a,b = data[g,0],data[g,1]
    s0,s1 = sum(v[1] for v in a.values()),sum(v[1] for v in b.values())
    picked = {j for j,v in a.items() if v[1]/s0>B[j]}
    contrast = fsum(b[j][1]/s1-B[j] if j in b else -B[j] for j in sorted(picked))
    z = (0,)*6
    cells = {j:tuple(u+v for u,v in zip(a.get(j,z),b.get(j,z))) for j in sorted(set(a)|set(b))}
    total = s0+s1
    odd,both,cycle = (sum(v[i] for v in cells.values()) for i in (3,4,5))
    left = sum(r[1] for j,r in cells.items() if j<=jmax)
    tv = fsum(max(0,v[1]/total-B[j]) for j,v in cells.items())
    phase = sum(r[5]*cexp(2j*pi*log(3)/log(4/3)*(j-t//2)) for j,r in cells.items())/cycle
    radius = sqrt(log(40)/(2*nb)) / (1 if g=='U' else .749)
    return (t,g,2*nb,odd/total,both/total,cycle/total,left/total,fsum(B[:jmax+1]),
            tv,contrast,radius,radius/sqrt(2),phase.real,phase.imag,abs(phase)), cells


def main():
    with (ROOT/'summary.tsv').open('w',newline='') as fp:
        writer = csv.writer(fp,delimiter='\t',lineterminator='\n')
        writer.writerow(fields)
        for t in SCHEDULE:
            data = read(t)
            for g in 'UH':
                values,cells = stats(t,g,data)
                writer.writerow([*values[:3],*('%.10f'%p for p in values[3:])])
    print('Verified %d rows, %d sample paths.'%(2*len(SCHEDULE),4*sum(SCHEDULE.values())))


if __name__=='__main__':
    main()
