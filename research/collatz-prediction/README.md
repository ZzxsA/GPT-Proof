# Finite Collatz prediction and the appearance of new primes

**ZzxsA and ChatGPT (OpenAI) · Research draft · 23 December 2026**

[Read the paper](collatz-prediction.pdf) · [LaTeX source](collatz-prediction.tex) · [中文简述](overview-zh.md) · [Finite checks](check.py)

The map is $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. We ask how hard it is to predict **one bit** of a finite orbit, $F_n(x)=T^n(x)\bmod 2$.

| Section | Result proposed in this draft |
| --- | --- |
| 2 | A bounded-depth AND/OR circuit lower bound for a single predicted bit, via average sensitivity. |
| 3–4 | One common high prefix makes first appearances of primes at least five encode every parity word. The two prediction problems also admit nonadaptive parallel reductions. |
| 5–6 | Across every low/high split, deterministic communication cost is within an additive doubly logarithmic term of the logarithm of the real rank of the sign matrix. At a balanced cut the bounds are $0.9499555\ldots k-O(\log k)$ and $0.9653844\ldots k+O(\log k)$. |
| 7–8 | Arguments addressing the $\mathsf{AC}^0$ parts of Problems 1.48, 1.50 and 1.51 in [Stérin's thesis](https://mural.maynoothuniversity.ie/id/eprint/19476/1/Tristan%20Sterin%20thesis.pdf). |

Here rank always means the ordinary real rank of the matrix with entries $(-1)^{F_n(x)}$. Nothing here settles convergence to 1, membership in $\mathsf{NC}$, or general sequential lower bounds. Independent review and priority checks are pending.

## Reproduce

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script enumerates all input words through length 14 for the parity and tile identities, checks a sampled common prefix for each length, tests the parallel OR on small examples, and checks a family of independent rows for cuts up to $k=10$. It does not certify the asymptotic rank bounds. Run `pdflatex collatz-prediction.tex` twice to rebuild the paper.
