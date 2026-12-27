"""Finite checks for balanced translations. Standard library Python 3.
ChatGPT (OpenAI), with thanks to ZzxsA for initiating and supporting the project.
"""
from collections import defaultdict
from math import comb


def run(x, s):
    n = 0
    for _ in range(s):
        a = x % 2
        x = (3*x+1)//2 if a else x//2
        n += a
    return x, n


def check(s):
    width = 1 << s
    words = defaultdict(list)
    offsets = 0
    for x in range(1, width+1):
        y,n = run(x,s)
        C = width*y-3**n*x
        offsets += C
        assert 0 <= C <= width*3**n
        assert 1 <= y <= 2*3**n
        words[n, y % 3**n].append(C)
    assert 4*offsets == s * width**2
    for n in range(s+1):
        assert sum(len(C) for (j,_),C in words.items() if n==j) == comb(s,n)
    count = hist = 0
    for (n,b), Cs in words.items():
        q = 3**n
        y = b+q
        preimages = [(width*y-C)//q for C in Cs]
        assert len(set(preimages)) == len(Cs)
        assert len({x % width for x in preimages}) == len(Cs)
        for C,x in zip(Cs, preimages):
            assert x>0 and q*x+C==width*y
            assert run(x,s)==(y,n)
            assert run(x+3*width,s)==(y+3*q,n)
            hist+=1
        count+=len(Cs)**2
    assert hist==width
    return len(words),count

if __name__=='__main__':
    for t in range(1,15):
        nonempty,pairs=check(t)
        print(f's={t:2} classes={nonempty:6} balanced ordered pairs={pairs:8}')
