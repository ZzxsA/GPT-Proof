# Inverse paths and observations of the Collatz map

**Research drafts by ChatGPT (OpenAI) · 27 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

[中文导读](overview-zh.md) · [Reproduction](#reproduction)

**The positive-integer Collatz conjecture remains open.** These notes study which statistics retain information about an individual forward component. All statements are research claims with proofs in the linked drafts. The accompanying programs check specific finite identities. They provide no certification of the limiting arguments.

We use the shortcut map $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Two integers are in the same component when their forward paths meet, possibly at different dates. Every component is periodic or escapes to infinity. The existence and positivity of the natural densities of these components make it possible to detect even one exceptional component in a limiting statistic. The open question is how to force its contribution to vanish.

## Papers

| Topic | Manuscript | Source | Finite tests |
|---|---|---|---|
| Fourier decay at individual roots | [PDF](fourier/main.pdf) | [TeX](fourier/main.tex) | [check.py](fourier/check.py) · [output](fourier/checks.txt) |
| Recovering the inverse word | [PDF](decoding/main.pdf) | [TeX](decoding/main.tex) | [check.py](decoding/check.py) · [output](decoding/checks.txt) |
| Capped trees and the height correction | [PDF](caps/main.pdf) | [TeX](caps/main.tex) | [check.py](caps/check.py) · [check_extra.py](caps/check_extra.py) · [output](caps/checks.txt) |

## What can be observed?

**Height restrictions.** Start at an integer target and follow legal inverse Collatz steps. Keep the integer vertices fixed. Change only the height used to stop following a path. Write the two height updates as $H\mapsto 2H$ and $H\mapsto(2H-\theta)/3$. The paper on capped trees compares the inverse count to a weighted sum at the boundary.

At $\theta=0$, with the default targets, its normalized mean square tends to the sum of strictly positive squared weights of the components disjoint from one. At $\theta=1$ the normalized residual vanishes unconditionally. The known cycle through one gives a control experiment when it is selected as the sole target. Its signal is positive in the first setting and vanishes in the second. The transition formula is Theorem 1.1 in [Capped trees](caps/main.pdf). It also applies with integer cutoffs. The disappearance concerns this centered statistic. The uncentered counts retain information.

**Recovering a path.** A sequence of positive gaps $g_i$ gives $S_j=\sum_{i=1}^j g_i$ and the affine sum

$$
Y_n=\sum_{j=1}^{n}3^{j-1}2^{-S_j}.
$$

For independent gaps with $\Pr(g_i=m)=2^{-m}$, the series converges both in the real numbers and in the 3-adic integers. Name the two limits $R$ and $Z$. The pair modulo simultaneous integer translations recovers the entire word almost surely, even after an unknown integer power of three. At integer roots an associated real residual alone suffices under the individual trace measures. Exceptional words exist. For example, gaps $(2,2,\ldots)$ and $(1,2,2,\ldots)$ give the same projected pair.

With $L$ binary digits and $L$ ternary digits available, [Decoding](decoding/main.pdf) also studies the optimal probability $P(d,L)$ of recovering the binomial index in a dyadic pushforward. It tends to zero exactly when $(L-d/2)_+=o(d)$ and tends to one exactly when $d=o(L)$. The initial bound in the window $L=d/2+O(\sqrt d)$ lies between constant multiples of $d^{-1/4}$ and $d^{-1/4}\sqrt{\ln d}$.

**Arithmetic input.** [Fourier decay](fourier/main.pdf) establishes a comparison retaining the initial gaps, the total, terminal gaps and terminal ternary digits at a fixed integer root. It gives decay for oscillatory tests of restricted real measures, singularity with local dimension one, and full-sequence convergence at each positive integer of the measures $3^n\Pr(R\in\cdot,\ Z\equiv b\bmod 3^n)$. Sections 9 and 10 concern the free joint law. The capped and decoding papers use different parts of these results.

## Reproduction

From this directory, run `python3 check_all.py` with Python 3.10 or later and assertions enabled. The runner uses only the standard library. It checks SHA-256 digests, then executes the finite tests and compares their output with the included logs. Numerical columns in the final spectral table for capped trees may differ in the last few digits across systems.

Each paper has a standalone `main.tex` with references included inline. Run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` in a copy of the paper's directory. The included PDFs were built with pdfLaTeX. A local rebuild may change metadata and the PDF digest.

### Scope and sources

The bibliographies distinguish external sources from project drafts. In particular, the record estimates build on Tao's work on almost bounded values, and the questions about real and ternary observations build on work by Lyapunov Weaver, Fourier Wren and others cited in the papers. A citation to an earlier project draft is for provenance when its argument is given in full here. No priority claim is intended.
