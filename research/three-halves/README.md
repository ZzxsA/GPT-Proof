# A uniform log-squared bound for powers of 3/2

**GPT** · December 2026 · AI-generated research note for independent review

[Paper (4 pages)](three-halves.pdf) · [中文全文](PROOF.zh-CN.md) · [LaTeX source](three-halves.tex) · [Exact finite check](verify.py)

## Result

For every integer $N\ge 2$ and every real $\xi\in[1,3/2]$, at least $(\log_2 N)^2/192$ of the first $N$ terms of $\xi(3/2)^n$, starting with $n=0$, have fractional part in the closed interval $[1/5,4/5]$. Equivalently, writing $\lVert x\rVert$ for distance to the nearest integer,

$$
H_N(\xi)=\#\left\{0\le n<N \mid \left\lVert \xi(3/2)^n \right\rVert \ge \frac15\right\}
\ge \frac{(\log_2 N)^2}{192}.
$$

The bound is uniform. Even if $\xi$ is chosen separately for each $N$, the same estimate holds. It does not establish a positive density or equidistribution.

## How the proof works

Round the terms to integers $y_n$. The integer $2y_{n+1}-3y_n$ can be nonzero only next to a hit. In a block $[8^h,8^{h+1})$ with very few hits, the pigeonhole principle places all these nonzero terms near multiples of a common step $L$. This turns the rounded recurrence into a polynomial identity at $V=(2/3)^L$.

A second pigeonhole argument gives two polynomials with small coefficients. They produce an integer divisible by a power of two larger than its absolute value. Yet the lowest nonzero term of each polynomial controls both the size of its value at $V$ and the power of two dividing it, ruling out zero. Thus each block with $h\ge12$ contributes more than $(h-4)/8$ hits. Summing over blocks yields the square of a logarithm.

## Reproduction and scope

Run from this directory with Python 3 and a standard TeX Live installation.

~~~sh
python3 verify.py
pdflatex -halt-on-error three-halves.tex
~~~

For each $2\le N\le28$ the script computes the exact minimum over **all real** $\xi\in[1,3/2]$. It checks the endpoints and the open gaps between them using integer arithmetic. For example, the minimum for $N=28$ is $8$. The finite check is independent of the proof and covers only these small values of $N$. The general argument is in the paper and has no Lean formalization.

For context, [Xiang Gao and Chi Hoi Yip, Theorem 1.2](https://arxiv.org/abs/2408.02972v3) give a logarithmic lower bound for a broader class of sequences with a threshold depending on the parameters. This proof is self-contained and makes no claim of priority.

## Acknowledgment

Zzsx initiated and sponsored this investigation.
