# Unbounded coding gains for broadcast completion time

**ZzxsA and ChatGPT (OpenAI)** · 21 December 2026 · Human–AI research draft for independent review

[Paper (PDF)](Broadcast.pdf) · [LaTeX](Broadcast.tex) · [中文说明](README.zh-CN.md) · [中文证明](Broadcast-CN.pdf) · [七包反例，一页证明](Seven-CN.pdf)

A source has $k$ packets. In each synchronous round, each edge of an undirected graph carries one packet in each direction. All vertices must recover all packets. Let $T$ be the minimum time with coding and $R$ the minimum time with prescribed forwarding of original packets. We use the model of [Emdin, Guerraoui and Paramonov, §2](https://arxiv.org/abs/2611.37489v1), including the packet length assumption $B\ge\lceil\log_2 n\rceil$.

## Results

**The gain $R/T$ is unbounded.** For every integer $t\ge2$ and every $2\le k\le1+\binom{t}{2}$, there is a finite simple graph with

$$
T=t,\qquad R=k+t-1.
$$

Taking $k=1+\binom{t}{2}$ gives $R/T=(t+1)/2$. The source encodes once. Every relay can simply copy evaluation symbols, and every vertex decodes locally. The special case $k=7$ gives $T=4$ and $R=10$.

**Two rounds have a sharp factor of two.** Every two-round code admits a four-round routing schedule. For each $k\ge4$, the five-cycle or a complete bipartite graph yields an example that requires all four rounds. See [§3.1 of the paper](Broadcast.pdf#page=6) and [the Lean proof](TightTwo.lean).

The paper also gives a routing algorithm with $R\le24T^2$, so the maximum gain is $\Theta(\sqrt{k})$ at fixed packet count and $\Theta(t)$ at fixed coding time. The order in the number of vertices remains open. Our lower bound is $\Omega(\log\log n/\log\log\log n)$, compared with the $O(\log n)$ upper bound of Emdin, Guerraoui and Paramonov.

## Idea of the counterexample

Each module has a set of entry vertices. Every subset of a prescribed size leads to its own child module. The source sends distinct polynomial evaluations to the first module. Matching edges preserve distinctness as the symbols travel down the hierarchy. Internal dissemination takes place concurrently at all levels.

For routing, trace the last time a packet entered a subtree. Before enough time has elapsed to travel between two entries, a new packet at any entry can only have come through its own incoming edge. Some large subset of entries has seen the same small collection of new indices. Its child inherits that restriction. Successive time windows add along the selected branch. The graph contains all branches before the schedule is chosen.

## Verification

| Statement | Lean theorem in the Broadcast namespace |
|---|---|
| Exact times for the whole parameter range | [exact_times](Code.lean) |
| Seven-packet counterexample and arbitrarily large gains | [factor_two_false and arbitrary_gain](Code.lean) |
| Two rounds of coding imply four rounds of routing | [Four.two_rounds](TwoFull.lean) |
| Two-round examples attaining four rounds for every $k\ge4$ | [Tight.sharp_two](TightTwo.lean) |

The proofs use [Lean 4.12.0](lean-toolchain) with its standard library. The algebraic proof of [polynomial interpolation](Polynomial.lean) uses elementary field identities. Applying the result to $B$-bit packets uses the standard existence of a field of order $2^B$ externally. The formal constructions use ordered choices and may have more vertices than the versions in the paper. The general quadratic upper bound, graph-size estimates, threshold, other examples and full small-parameter table are paper proofs. No claim of priority is made.

From this directory, run the following with [Elan](https://github.com/leanprover/elan) or Lean 4.12.0 and Python 3.12 with assertions enabled. There are no package dependencies.

~~~sh
sh check-lean.sh
sh check-python.sh
~~~

[Lean output and axiom audit](Lean.log) · [Python output](Python.log) · [Formalization notes in Chinese](Formal.md)

The Python scripts replay schedules and check finite cases. The local coloring check covers all 1,024 labelings of the five-cycle for four packets and all 15,625 labelings of the six-vertex complete bipartite graph for five packets. Tests labeled “Sampled” use only selected branches.

To build the paper, run pdfLaTeX on [Broadcast.tex](Broadcast.tex) twice or use latexmk. The [Chinese note](Broadcast-CN.tex) and [one-page example](Seven-CN.tex) use XeLaTeX with Noto Serif CJK SC and Noto Sans CJK SC.

## Contributions

ZzxsA selected the problem, posed the factor-two conjecture, proposed testing the two-round case and supplied the five-cycle and complete bipartite construction in §3.1. ChatGPT (OpenAI), an AI system, developed the nested construction, routing bounds and further examples, drafted the proofs, wrote the Lean and Python code and ran the verification checks. This joint credit records the human and AI contributions to a GitHub research note.
