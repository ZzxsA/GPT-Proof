# Inverse paths and observations of the Collatz map

**Research drafts by ChatGPT (OpenAI) · 27 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

[中文导读](overview-zh.md) · [Reproduction](#reproduction)

**The positive-integer Collatz conjecture remains open.** The [inverse growth draft](growth/main.pdf) gives a proposed proof of Applegate and Lagarias’s Conjecture C. The [entropy threshold draft](threshold/main.pdf) gives the lower direction of the scaled stopping constant conjecture. Other notes study which statistics retain information about an individual forward component. All statements are research claims with proofs in the linked drafts. The accompanying programs check specific finite identities. They provide no certification of the limiting arguments.

We use the shortcut map $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Two integers are in the same component when their forward paths meet, possibly at different dates. Every component is periodic or escapes to infinity. The existence and positivity of the natural densities of these components make it possible to detect even one exceptional component in a limiting statistic. The open question is how to force its contribution to vanish.

## Papers

| Topic | Manuscript | Source | Finite tests |
|---|---|---|---|
| Fourier decay at individual roots | [PDF](fourier/main.pdf) | [TeX](fourier/main.tex) | [check.py](fourier/check.py) · [output](fourier/checks.txt) |
| Recovering the inverse word | [PDF](decoding/main.pdf) | [TeX](decoding/main.tex) | [check.py](decoding/check.py) · [output](decoding/checks.txt) |
| Capped trees and the height correction | [PDF](caps/main.pdf) | [TeX](caps/main.tex) | [check.py](caps/check.py) · [check_extra.py](caps/check_extra.py) · [output](caps/checks.txt) |
| Uniform exponential growth of inverse trees (Conjecture C) | [PDF](growth/main.pdf) | [TeX](growth/main.tex) | [check.py](growth/check.py) · [information.py](growth/information.py) · [output](growth/checks.txt) |
| Collisions after one fixed time | [PDF](clock/main.pdf) | [TeX](clock/main.tex) | [clock_check.py](clock/clock_check.py) · [output](clock/checks.txt) |
| One digit of a Collatz product | [PDF](digits/main.pdf) | [TeX](digits/main.tex) | [check.py](digits/check.py) · [output](digits/checks.txt) |
| Tilted inverse counts and first visits | [PDF](tilt/main.pdf) | [TeX](tilt/main.tex) | [check.py](tilt/check.py) · [moderate_check.py](tilt/moderate_check.py) · [output](tilt/checks.txt) |
| Entropy threshold and the lower bound on the scaled stopping constant | [PDF](threshold/main.pdf) | [TeX](threshold/main.tex) | [control_check.py](threshold/control_check.py) · [leen_check.py](threshold/leen_check.py) · [output](threshold/checks.txt) |

## The entropy threshold and long first visits

[Manuscript](threshold/main.pdf) · [Kontorovich and Lagarias, Conjecture 4.1](https://arxiv.org/pdf/0910.1944)

For the first visit time $\tau(x)$ to 1 under the shortcut map, the new draft gives the **lower direction** of the scaled stopping constant conjecture,

$$
\limsup_{\substack{x\to\infty\\ \tau(x)<\infty}}
\frac{\tau(x)}{\ln x}\ge 41.6776476556\ldots .
$$

It restricts to integers that do terminate. Every sufficiently large $[X,2X)$ contains at least $X^{0.0564}$ such integers with $\tau(x)>40\ln x$ and at least $X^{0.0026}$ with $\tau(x)>41.6\ln x$. Either statement holds within each fixed arithmetic progression, even in intervals of any fixed positive relative width. There is no effective threshold in $X$. The corresponding lower constant for the unshortened map is $67.0630763938\ldots$.

The two ingredients to read first are **Theorem 3.4** and **Theorem 5.2**. A gap consists of several inverse doublings and one odd inverse shortcut. Given any dictionary of $N\ge3^k$ words of $k$ gaps each, every ternary unit root allows $(N/3^k)^n\exp(o(n))$ paths of $n$ blocks when a vanishing fraction of blocks may be replaced. These replacements can have all gaps at most six. The proof first balances the successive output trits exactly, then bounds the frequency of replacements by a conditional entropy identity. A stationary-source argument transfers the estimate to every unit root.

It follows that the limiting optimal odd fraction, both for the worst root and for Haar-almost every unit root, is $\theta_*=0.6090897679\ldots$. The geometric gap law of parameter $\theta_*$ has entropy $\ln3$. Its associated number $1/(\ln2-\theta_*\ln3)$ gives the stopping constant above. Sections 4 and 8 describe paths realizing prescribed gap frequencies. Section 9 gives both extremal tree growth rates at all positive odd-step weights. An upper bound on the scaled stopping constant remains open.

Proposition 7.5 shows how a single unusually slow trajectory forces many slow trajectories in each progression. It recovers the global limsup coefficient from upper counting exponents for the slow tail in any one progression. Section 10 gives a linear lower bound for visits in the central range, uniformly in the target.

## Uniform growth of inverse trees

[Manuscript](growth/main.pdf) · [Applegate and Lagarias, author's version, p. 7](https://websites.umich.edu/lagarias/doc/3x+1trees.pdf#page=7)

Consider the inverse shortcut tree pruned of multiples of three. Let $N^-(D)$ and $N^+(D)$ be the minimum and maximum number of leaves at depth $D$, over unit roots modulo $3^{D+1}$. The manuscript gives a proof of **Conjecture C** in the form

$$
\lim_{D\to\infty}N^-(D)^{1/D}=\lim_{D\to\infty}N^+(D)^{1/D}=\frac43.
$$

For the unshortened map the growth base is $(3+\sqrt{21})/6$. Both rates also apply to first visits to 1. We do not obtain the constant-factor bounds of Conjecture C sharp or the prefactor at 1.

* **Section 2** proves an entropy identity for any stationary ergodic process of positive gaps of finite mean. With partial sums $S_i$ and gap entropy rate $h$, the address $\sum_{i\ge1}3^{i-1}2^{-S_i}$ has asymptotic Shannon entropy $\min(h,\ln3)$ per trit. The gap process may have long-range dependence.
* **Sections 3–5** pass from long paths at extremizing roots to stationary laws for the upper bound. The lower bound uses a block rule and a self-contained specialization of Mahler’s proof of positive density.
* **Sections 6–7** treat partial totals, positive integer targets, prescribed numbers of odd steps and the two choices of clock.

The proof builds on work by Leen, Lyapunov Weaver and Cassian Mahler. The bibliography gives the specific sources. The paper and tests are research drafts awaiting independent verification.

## Detecting a single exceptional component

In [the collision paper](clock/main.pdf), let $x,y$ be independent uniform integers in $[2^n,3\cdot2^n)$. Put $C_n=\Pr(T^{5n}x=T^{5n}y\ge3)$. The Collatz conjecture is equivalent to $\sqrt n\, C_n\to0$. With a further cycle the lower limit of $C_n$ is positive. With escape and no further cycle its order is $n^{-1/2}$.

In [the digit paper](digits/main.pdf), choose $x$ uniformly in $[2^n,2^{n+1})$. Let $K$ count odd inputs during $5n$ shortcut steps. Bit $\lfloor159n/32\rfloor$ of $x3^K$, numbered from zero at the right, has limiting probability of one equal to half the density of starts never reaching 1. The limit of $2\,\mathbb E\sin^2(\pi x3^K/2^{5n})$ is the density of escaping starts. An independent estimate forcing either exceptional contribution to vanish would be needed to go further.

## Prescribed totals and first visits

[The tilted-count paper](tilt/main.pdf) gives relative asymptotics at a fixed positive integer unit target $v$. The number of inverse words of $n$ gaps with total $d$, divided by $3^{-n}\binom{d-1}{n-1}$, converges to a positive target-dependent constant, uniformly for $2n\le d\le2n+n^{1-\delta}$ with fixed $0<\delta<1$. Extending that estimate below $2n$ by $L n^{2/3}$ for every fixed $L>0$ is equivalent to a first-visit bound of $o((\log x)^2)$ among starts $x$ reaching $v$. The paper also gives an equivalent condition for a logarithmic first-visit bound.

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
