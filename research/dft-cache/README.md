# Cache Size and the I/O Complexity of Exact Fourier Transforms

**Mo Li, ChatGPT (OpenAI), and Ziwei Hong**  
Research manuscript · 27 December 2026

[Paper (PDF)](dft-cache.pdf) · [LaTeX source](dft-cache.tex) · [Finite checks](checks.py)

How many block transfers does an algorithm need if it can choose any linear computation for the DFT? The input consists of $n$ blocks of $B$ complex numbers. The cache holds $c\ge2$ blocks. The algorithm can write temporary data to disk, and each transfer reads or writes one aligned block. Both input and output use natural order. Local linear arithmetic is free, and the access trace is fixed before the input is given.

## Main results

Write $Q$ for the minimum transfer count of the exact $nB$-point DFT. Theorem 1 gives, uniformly over all block widths,

$$
\frac{\log\log c}{\log\log n}\to\beta\in[0,1]
\quad\Longrightarrow\quad
Q=n(\log n)^{(1-\beta)/2+o(1)}.
$$

For $R=1+\log n/\log c$, Theorems 2 and 3 give absolute constants $a>0$ and $A>1$ such that, for each fixed $1/2<\theta<1$,

$$
\max\{2n,a n\sqrt R\}\le Q\le C_\theta n\min\{R,A^{\log^* n}R^\theta\}.
$$

For example, $c=\lceil 2^{\sqrt{\log n}}\rceil$ gives exponent $1/4$. The iterated logarithm leaves a gap for arbitrary cyclic lengths when $R$ grows extremely slowly.

## Memory that varies during execution

Let $m_t$ be the rank of the complete fast state just before transfer $t+1$, divided by the block width and rounded up. Set $m_q=0$ after the last of $q$ transfers. Theorem 4 gives

$$
\sum_{t=1}^q\sqrt{\log\min\{n,2+m_t\}}\ge a' n\sqrt{\log n}.
$$

Consequently the same logarithmic exponent holds if only the geometric mean of $\max\{2,m_t\}$ is bounded by $c$. The lower bound also applies to a sequence of linear programs converging to the exact transform at each fixed size. The fixed positive error problem as the length grows remains open here.

## Reading the paper

- Sections 2 and 3 reduce a disk trace to linear exchange. The graph bound is [Li and Hong, Theorem 1.1](https://hexagonmath.org/pdf/2612.08386v1). The related [exchange manuscript](../exchange/) treats total traffic and peak load.
- Section 4 gives the upper bound for arbitrary cyclic lengths, including the final permutation. It uses the [finite Fourier transform constructions](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026).
- Section 5 treats reads alone, real differentiable computation on countably many traces, wide transposition and convolution.
- Appendix A derives the fixed-cache exponent by batching independent executions. The sharper pointwise estimate uses the communication argument.

The [earlier outline](../fourier-followups/) sketches the fixed-cache exponent. The separate [local read-count paper](../fourier-capacity/) studies a model with read-only input and no temporary disk writes.

## Reproduction

The paper has a single source file with the figure and bibliography included. Build it in a TeX Live installation with pdfLaTeX, TikZ and cleveref.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error dft-cache.tex
python3 checks.py
```

Three runs of pdfLaTeX also suffice. The script requires Python 3.10 or newer and only the standard library. It checks the following finite instances.

- Chirp phases, cyclic transposition, block transforms and natural output order for $2\le n\le16$, with $1\le B\le16$ for the layout and transform comparisons.
- Exact rational shear and occupied-register identities, with workspace recovery for lengths 2 through 12.
- The session partition inequality on 219,329 integer profiles with $2\le n\le6$ and at most seven transfers.

The complex comparisons use floating-point arithmetic. The finite checks can detect sign, layout and restoration errors. The asymptotic estimates rely on the proofs and the cited external theorems.
