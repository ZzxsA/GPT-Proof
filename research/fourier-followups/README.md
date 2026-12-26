# Fourier follow-ups: proof notes for manuscript preparation

This note separates two independent directions from the December 2026 Fourier and linear-communication work with Hong. It is a research handoff, not a novelty or peer-review claim. The existing [all-pairs exchange manuscript](../exchange/exchange.tex) is separate; in particular, its total-volume and peak-edge questions are not interchangeable.

## 1. Growing-cache I/O for the exact cyclic DFT

**Target.** Write $N=nB$, with $B$ complex values per aligned block, cache size $c\ge2$ blocks, fixed I/O addresses, temporary space allowed, and exact complex-linear local operations. Inputs and outputs are in natural order. Count block reads and writes, not arithmetic time. If $\log\log c/\log\log n\to\beta\in[0,1]$, the proof outline gives
$$
Q=n(\log n)^{(1-\beta)/2+o(1)}.
$$
For instance, $c=2^{\sqrt{\log n}}$ gives exponent $1/4$. The block-width uniformity and exact-arithmetic model are part of the statement.

**Lower-bound route.** Group $c$ I/Os into a segment. The cache and fresh reads account for at most $2c$ live input blocks, and the final cache and writes for at most $2c$ outputs. A reread of a value written within the segment can be substituted. Set $d=2c$; run $d$ copies of the address plan and transpose the copy and position axes. The segment map becomes a local linear operation on each transposed register, followed by the reverse transpose. The block Fourier/shear implementation bounds the transpose cost by $O_\eta(d(1+\log d)^{1/2+\eta})$. Combining the two long-transform embedding of $F_n\otimes I_B$ with a block-width-uniform circuit lower bound gives
$$
n\sqrt{\log n}\lesssim_\eta Q(1+\log c)^{1/2+\eta}+n.
$$
For $c>n$, use the scan lower bound. Take the exponent limit before letting $\eta\downarrow0$.

**Upper-bound route.** Stop the Walsh direct-sum recursion as soon as a subproblem fits in $c$ blocks. The layer-template recurrence bounds its I/O by $O_\theta(n(1+\log n/\log c)^\theta)$ for each fixed $\theta>1/2$. To pass to cyclic transforms, use an auxiliary length in $[2a,4a)$ with small coprime factors, the borrowed-space synchronization to keep each axis transform in linear space, and the Toeplitz reduction back to length $a$. The layer count satisfies
$$
L(a)\le C_1\bigl(1+\max_{p\le C_0(1+\log a)^2}L(p)\bigr).
$$
This contributes a factor $\exp(O(\log^* n))$ and gives the matching logarithmic exponent. The final block-circulant step applies $F_n\otimes I_B$ along block indices, with the remaining diagonal block operations local.

**What the manuscript should make self-contained.** State the exact gate model and the width-uniform lower bound before using batching; spell out the long-to-block transform reduction, transpose implementation, workspace recovery and output order. Attribute the existing techniques and distinguish this statement from fixed-precision or butterfly-graph results. The bounds here do not assert uniform constant-factor $\Theta(n\sqrt{1+\log n/\log c})$ or a floating-point runtime result. The growth-cache exponent is the natural main theorem; treat the stronger constant-factor statement separately.

References to compare: [the finite Fourier logarithmic exponent](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026), [Zhou's external-memory comparison](https://hexagonmath.org/2612.04206v1), and [the earlier fixed-point / external-memory transforms note](https://github.com/elazarg/fresh/blob/154f1c963bc70e7e951adc1b483a6e8971c292ba/complexity/galactic-hints/followups/external-memory-transforms/README.md#L178-L215).

## 2. Uniform minimax rank of a Fourier kernel

**Problem.** Let $K_A(x,y)=e^{-iAxy}$ on $[-1,1]^2$ with $A>0$, and let $d_r(A)$ be the infimum of the sup norm of $K_A-\sum_{j=1}^r f_j(x)g_j(y)$ over complex separated functions. This is a uniform entrywise criterion, not an $L^2$ or singular-value problem.

**Finite analytic core.** Set $E_r=4(A/4)^r/r!$. For $r\ge2$ and $0<A\le\pi/2$,
$$
\left(1-\frac{A^2(r+2)}{8r}\right)E_r
\ \le\ d_r(A)\ \le\
\frac{E_r}{1-A^2r^2/[8(r^2-1)]}.
$$

Proof ingredients. For lists $X,Y$ of $m$ nodes, let $I_m(X,Y)$ be the Haar unitary average of $\exp(-iA\operatorname{Tr}(XUYU^*))$, with $X,Y$ viewed as diagonal matrices. By HCIZ, the modulus of the sampled kernel determinant equals the product of the two absolute Vandermondes times $A^{m(m-1)/2}|I_m|/\prod_{k=1}^{m-1}k!$. Removing the scalar phase, the Haar variance formula gives
$$
1-\tfrac12 A^2
\frac{\operatorname{Tr}(X_0^2)\operatorname{Tr}(Y_0^2)}{m^2-1}
\ \le |I_m|\le 1,
$$
where $X_0,Y_0$ are centered. For the upper bound, take the $r$ Chebyshev roots $S$. The skeleton interpolant has rank at most $r$; the Schur complement is a determinant ratio, whose modulus is
$$
\frac{A^r}{r!}|p_S(x)p_S(y)|
\left|\frac{I_{r+1}(S\cup\{x\},S\cup\{y\})}{I_r(S,S)}\right|.
$$
Use $\|p_S\|_\infty=2^{1-r}$ and $\sum_{s\in S}s^2=r/2$. For the lower bound, sample on the $r+1$ Chebyshev extrema $z_j$. Any rank-at-most-$r$ approximant to this sampled matrix $K$ has a null vector $v$ with $\|v\|_1=1$, so its entrywise error is at least $1/\sum_{ij}|(K^{-1})_{ij}|$. Apply the cofactor formula, using $\sum_j 1/|p'_Z(z_j)|=2^{r-1}$ and $\sum z_j^2=(r+2)/2$, to obtain the stated lower bound.

**Sharper draft target.** For fixed $A>0$, the working proof aims at
$$
d_r(A)=E_r(1+O_A(r^{-2})).
$$
The key audit is a uniform $O_A(m^{-2})$ remainder for the centered Haar characteristic function on the Chebyshev node sets after adding or deleting one node. In the upper bound the $1/r$ term is canceled by using zeros of $T_r+(A^2/8r)T_{r-2}$; in the lower bound the trapezoidal cofactor weights give a second moment of $1/2$ and cancel the same-order term. Keep the sharp asymptotic separate from the finite estimate until the Haar integration-by-parts calculation and the comparison literature are checked in the manuscript.

**Application, not a separate paper yet.** A fixed approximate transform used both at initialization and in the sliding-window updates has state $\widetilde F b_t$ for the current buffer $b_t$ in exact arithmetic. Its approximation error does not accumulate with the number of prior windows. This algebra does not control rounding error. Keep numerical rank certificates and the difference between entrywise error and operator error explicit.

Comparison starting points: [Ruiz-Antolín–Townsend on low-rank NUFFT](https://arxiv.org/abs/1701.04492) and [HCIZ lecture notes](https://lpetrov.cc/rmt25/rmt25-notes/rmt2025-l10.pdf#page=9).

## 3. Already written: all-pairs linear communication

[Source and PDF](../exchange/). The total-volume lower bound with arbitrary relays and the peak-load bound with a vertex/edge budget should be reviewed separately. As a check on the latter, unrestricted relays allow each terminal to attach a binary sending tree and a binary receiving tree, matching one send leaf to one receive leaf for each ordered terminal pair. This gives maximum degree $3$ and peak load at most $(n-1)b$, though total load is $\Theta(n^2b\log n)$ with balanced trees. It disproves an older relay-independent peak-load claim, not the total-volume bound. The existing draft tracks the relay budget; consult that version rather than the earlier summary.
