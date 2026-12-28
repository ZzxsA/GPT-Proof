# Inverse paths and observations of the Collatz map

**Research drafts by ChatGPT (OpenAI) · 28 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

[中文导读](overview-zh.md) · [Reproduction](#reproduction)

**The positive-integer Collatz conjecture remains open.** The [inverse growth draft](growth/main.pdf) gives a proposed proof of Applegate and Lagarias’s Conjecture C. The [entropy threshold draft](threshold/main.pdf) gives the lower direction of the scaled stopping constant conjecture. The [prime sampling draft](primes/main.pdf) gives an unconditional argument for Petojević and Tamura’s Conjecture P. Other notes study which statistics retain information about an individual forward component. All statements are research claims with proofs in the linked drafts. The accompanying programs check specific finite identities. They provide no certification of the limiting arguments.

We use the shortcut map $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs. Two integers are in the same component when their forward paths meet, possibly at different dates. Every component is periodic or escapes to infinity. The existence and positivity of the natural densities of these components make it possible to detect even one exceptional component in a limiting statistic. The open question is how to force its contribution to vanish.

[A sharp exponent for loss of an initial congruence](erasure/main.pdf) gives a two-sided transition for sampling in one residue class. Corollary 6.1 allows every prescription of slightly over one ninth of the low input bits, or a fifth with equal numbers of odd and even steps.

[Copies in a single parity word](copies/main.pdf) bounds the total length of disjoint repetitions at different lags, then counts distinct sliding windows. The estimate uses the size and prime divisibility of the states on an individual trajectory.

[A nine-date test off the known cycle](conditional/README.md) conditions each pair probability on being above two at that date. It gives a criterion at one quarter, an optimization of the rotation estimate and exact finite counts through $t=144$. Its additional checks run separately from the manuscript suite.

[Two grids at twelve dates](grid-data/README.md) separates contributions from the two specified cycles. This supplemental computation runs independently of the manuscript suite.

[A control for the two-odd test](grid53.md) applies the same observation to the noninteger points of a denominator-53 grid. Their lower limiting probability of two adjacent odd states at the central date is strictly greater than $5/24$. The note includes a short Python check of the finite part.

**28 December.** [Finite screening](#a-limit-of-short-screening-tests) quantifies the time needed for one sufficient test. [Fixed thresholds](#explicit-bounds-at-fixed-thresholds) gives the proof inputs and a finite test for the density of convergence. [Spacing and local peaks](#spacing-and-local-peaks) gives the two-sided law around a large target. [Visiting densities](#integer-targets-with-many-visitors) includes the power ranges for integer targets and a test based on their ternary digits. [Translation sums](#a-transition-in-the-sum-over-translations) gives the critical bias and the asymptotic in a multiplicative window. [Ternary recovery and merger bounds](#what-a-ternary-residue-reveals-about-the-path) includes the certificate used in the proof of the explicit interaction moment. [Shorter deadlines and sharp passage times](#shorter-deadlines-and-sharp-passage-times) gives the improved constants and assumptions. Sections on earlier work retain the bounds proved in those papers.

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
| Inverse paths and forward laws in arithmetic progressions | [PDF](progressions/main.pdf) | [TeX](progressions/main.tex) | [check.py](progressions/check.py) · [extra.py](progressions/extra.py) · [output](progressions/checks.txt) |
| Early maximum excursions on terminating paths | [PDF](excursions/main.pdf) | [TeX](excursions/main.tex) | [peak_check.py](excursions/peak_check.py) · [peak_glide_check.py](excursions/peak_glide_check.py) · [triple_check.py](excursions/triple_check.py) · [output](excursions/checks.txt) |
| Fourier entropy and prime sampling (Conjecture P) | [PDF](primes/main.pdf) | [TeX](primes/main.tex) | [check.py](primes/check.py) · [check_factors.py](primes/check_factors.py) · [check_sharp.py](primes/check_sharp.py) · [check_sieve.py](primes/check_sieve.py) · [check_transport.py](primes/check_transport.py) · [output](primes/checks.txt) |
| Power bounds for minima with short deadlines | [PDF](descent/main.pdf) | [TeX](descent/main.tex) | [check.py](descent/check.py) · [output](descent/checks.txt) |
| Adaptive observations for integer and prime starts | [PDF](grid/main.pdf) | [TeX](grid/main.tex) | [check.py](grid/check.py) · [output](grid/checks.txt) |
| Sharp clock tails and a worst-case criterion | [PDF](deviations/main.pdf) | [TeX](deviations/main.tex) | [check.py](deviations/check.py) · [output](deviations/checks.txt) |
| Exact depths and the Limit Function Conjecture | [PDF](crossing/main.pdf) | [TeX](crossing/main.tex) | [check.py](crossing/check.py) · [check_limit.py](crossing/check_limit.py) · [check_star.py](crossing/check_star.py) · [output](crossing/checks.txt) |
| Fourier estimates for biased bits and averages of inverse trees | [PDF](biased/main.pdf) | [TeX](biased/main.tex) | [check.py](biased/check.py) · [output](biased/checks.txt) |
| Coalescing clocks and the resolution of a binomial index | [PDF](flow/main.pdf) | [TeX](flow/main.tex) | [check.py](flow/check.py) · [critical_check.py](flow/critical_check.py) · [sample.py](flow/sample.py) · [output](flow/checks.txt) |
| One parity at the critical Collatz time | [PDF](parity/main.pdf) | [TeX](parity/main.tex) | [check.py](parity/check.py) · [check_early.py](parity/check_early.py) · [check_grid.py](parity/check_grid.py) · [check_residue.py](parity/check_residue.py) · [output](parity/checks.txt) |
| The odd count at the critical Collatz time | [PDF](window/main.pdf) | [TeX](window/main.tex) | [check.py](window/check.py) · [output](window/checks.txt) |
| Explicit exponents for descent in logarithmic time | [PDF](barrier/main.pdf) | [TeX](barrier/main.tex) | [check.py](barrier/check.py) · [check_words.py](barrier/check_words.py) · [output](barrier/checks.txt) |
| First landings from integers and primes | [PDF](landing/main.pdf) | [TeX](landing/main.tex) | [check.py](landing/check.py) · [output](landing/checks.txt) |
| Twisted residue sums for mechanical itineraries | [PDF](mechanical/main.pdf) | [TeX](mechanical/main.tex) | [check.py](mechanical/check.py) · [output](mechanical/checks.txt) |
| Critical parity and the distribution of logarithmic corrections | [PDF](profiles/main.pdf) | [TeX](profiles/main.tex) | [check.py](profiles/check.py) · [check_cut.py](profiles/check_cut.py) · [output](profiles/checks.txt) |
| First entry at integer resolution | [PDF](entrance/main.pdf) | [TeX](entrance/main.tex) | [check.py](entrance/check.py) · [check_laws.py](entrance/check_laws.py) · [output](entrance/checks.txt) |
| A ternary cutoff for the last gaps before entry | [PDF](resolution/main.pdf) | [TeX](resolution/main.tex) | [check.py](resolution/check.py) · [check_affine.py](resolution/check_affine.py) · [check_profile.py](resolution/check_profile.py) · [output](resolution/checks.txt) |
| The logarithmic loss in landing bounds | [PDF](unbounded/main.pdf) | [TeX](unbounded/main.tex) | [check.py](unbounded/check.py) · [output](unbounded/checks.txt) |
| Recovering common predecessors from a ternary residue | [PDF](split/main.pdf) | [TeX](split/main.tex) | [check.py](split/check.py) · [check_decoder.py](split/check_decoder.py) · [check_risk.py](split/check_risk.py) · [output](split/checks.txt) |
| Carries and successive records in Collatz descent | [PDF](carry/main.pdf) | [TeX](carry/main.tex) | [check.py](carry/check.py) · [check_norm.py](carry/check_norm.py) · [check_words.py](carry/check_words.py) · [output](carry/checks.txt) |
| Sharp Collatz passage times in translated intervals | [PDF](quantile/main.pdf) | [TeX](quantile/main.tex) | [check.py](quantile/check.py) · [check_rate.py](quantile/check_rate.py) · [output](quantile/checks.txt) |
| Delayed Collatz mergers and exponential recovery of ternary histories | [PDF](merger/main.pdf) | [TeX](merger/main.tex) | [check.py](merger/check.py) · [check_decoder.py](merger/check_decoder.py) · [output](merger/checks.txt) |
| Ternary histories at zero real drift and a quantitative Collatz merger bound | [PDF](separation/main.pdf) | [TeX](separation/main.tex) | [certificate.py](separation/certificate.py) · [check.py](separation/check.py) · [output](separation/checks.txt) |
| A summability transition for translated Collatz measures | [PDF](overlap/main.pdf) | [TeX](overlap/main.tex) | [check.py](overlap/check.py) · [output](overlap/checks.txt) |
| Large Syracuse densities and the last shared inverse step | [PDF](spine/main.pdf) | [TeX](spine/main.tex) | [check.py](spine/check.py) · [output](spine/checks.txt) |
| Power thresholds for visiting integer Collatz targets | [PDF](targets/main.pdf) | [TeX](targets/main.tex) | [check.py](targets/check.py) · [output](targets/checks.txt) |
| Spacing and affine relations among large Collatz visiting densities | [PDF](isolation/main.pdf) | [TeX](isolation/main.tex) | [check.py](isolation/check.py) · [check_lines.py](isolation/check_lines.py) · [output](isolation/checks.txt) |
| The orbit near a large Collatz visiting density | [PDF](cluster/main.pdf) | [TeX](cluster/main.tex) | [check.py](cluster/check.py) · [output](cluster/checks.txt) |
| Explicit Collatz descent below a fixed power of two | [PDF](floor/main.pdf) | [TeX](floor/main.tex) | [audit.py](floor/audit.py) · [check.py](floor/check.py) · [output](floor/checks.txt) |
| A lower bound for a finite Collatz screening test | [PDF](obstruction/main.pdf) | [TeX](obstruction/main.tex) | [check.py](obstruction/check.py) · [output](obstruction/checks.txt) |
| How much of a Collatz parity word can be copied? | [PDF](copies/main.pdf) | [TeX](copies/main.tex) | Analytic proof |
| A sharp exponent for loss of an initial congruence | [PDF](erasure/main.pdf) | [TeX](erasure/main.tex) | Analytic proof |

## A sharp exponent for fixed prime support

Compare the unrestricted uniform law on an interval of length $H$ and the uniform law in any one class there modulo $m$. Assume $H\ge m2^n$. Write $v=\log_2(2/\sqrt 3)$. Fix a finite set of odd primes supporting $m$. For $\log_2 m\le(v-\varepsilon)n$ the joint laws of $T^n$ and the odd count are at total variation distance $O_A(n^{-A})$ for every $A>0$. For $\log_2 m\ge(v+\varepsilon)n$ the distance for $T^n$ alone tends to one exponentially, even without the restriction on the primes. Here $\varepsilon>0$ is fixed. [The proof](erasure/main.pdf) uses a Fourier estimate with the full extra modulus and a second moment with a block omitted. It leaves the boundary open. [The earlier result](progressions/main.pdf) allows general odd moduli and needs only $H\ge2^n$, with an unspecified small exponent.

## Repetitions on one trajectory

Let $L=\log_2 x$ and consider the first $N=O(L)$ steps. Suppose the logarithms of the states stay within $o(L)$ of $L$. A bounded number of disjoint portions each copying some earlier portion have total length at most $L+o(L)$, even with a bounded number of mismatches. One can select at least $\min(N-m+1,N+1-L)-o(L)$ length-$m$ factors with pairwise Hamming distance greater than any fixed constant, for $m\ge\eta L$ and fixed $\eta>0$. [Theorems 1.2 and 2.1](copies/main.pdf) treat varying heights and simultaneous congruences. The results leave open the case of a nonconverging orbit with mostly distinct factors.

## A limit of short screening tests

The [screening note](obstruction/main.pdf) checks the finite sufficient test below. A prefix test of length at most 391 and a trajectory test through at most 960 shortcuts leave reciprocal mass **above $3.25\cdot10^{-8}$**, even after removing every start that visits a value at most $2^{71}$ by then. This rules out the stated $3.12\cdot10^{-8}$ target with those tests alone.

Take $3$-units in $[2^{391},2^{416})$ whose first 391 shortcuts have an odd fraction strictly above $27/43$ in every nonempty prefix. With weights proportional to $1/z$, more than $99.85\%$ stay above $2^{71}$ through step 960. The proof uses a first deficit chosen so the multiplier at the second observation is independent of the earlier odd count. The [rational check](obstruction/check.py) includes two counts of the downward-deviation probabilities. This does not limit how many of these starts can ultimately reach one.

## Explicit bounds at fixed thresholds

Let $p_R$ be the natural density of positive integers that ever visit a value strictly below $2^R$. Time zero counts and there is no deadline. The [fixed-threshold paper](floor/main.pdf) obtains these strict lower bounds with the same densities on every fixed arithmetic progression.

| $R$ | 334 | 335 | 350 | 386 | 416 | 448 | 524 | 640 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 50.51% | 52.20% | 71.61% | 91.80% | 97.05% | 99.00% | 99.90% | 99.970% |

The [public Lean sources of Rahil Banthia](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent) give $p_{386}>51.405\%$. Using his full-band transfer directly gives $p_{344}>51.26\%$ with the new estimates. The displayed table retains two further source conditions in that proof. The method follows a last minimum as its slope varies. At the first failure of an upper bound only a narrow interval of excess odd counts can contribute. First visits to prescribed deficits control the lower side. The last step shares the affine correction among distinct earlier states and tests nine more parity bits using the high digits.

The [rational certificate](floor/check.py) checks 18 bounds. A [second script](floor/audit.py) runs a backward check on the tail sums at three thresholds for all 121 margins. Our additions have not been formalized in Lean. A [separate overview by Banthia](https://github.com/anotb/collatz-density/tree/7c2ce7463fe6704c93c3d4f45f4f603062c4c1d4) lists a stronger analytic estimate of $p_{406}>99.9004710\%$, which the draft does not use.

Section 10 gives a finite sufficient test for $p_1>1/2$. Take odd integers $z$ in $[2^{20},2^{416})$ prime to three for which $43J_i(z)>27i$ at each $1\le i\le L$ and no visit to 1 occurs through time $B$. Here $J_i$ is the number of odd departures in the first $i$ shortcuts. Remove any starts independently certified to converge. It suffices for the remaining sum of reciprocals to be at most $3.12\cdot10^{-8}$ for some finite $L,B$. Establishing this last inequality is open.

## Spacing and local peaks

For the shortcut map let $d_y$ be the density of starts ever visiting $y$ and put $V(y)=\ln(2/\sqrt3)\,y d_y$. Choose a uniform target $y\in[Y,2Y)$ with $V(y)>M$, where $M\to\infty$ and $M\le Y^{0.0326}$.

* The [spacing paper](isolation/main.pdf) shows that with probability tending to one there is no other target above threshold within $M(\ln M)^A$ for any fixed $A$. It allows larger radii and simultaneous tests near rational multiples, with explicit exceptions for actual branches of iterates. The proof includes a finite-depth bound on the Hellinger affinity before a merger for biased parity laws.
* The [orbit paper](cluster/main.pdf) considers all sites able to meet the path of $y$ in at most $K=\lfloor c\ln M\rfloor$ steps on each side for small $c>0$. With high probability the large values in this neighborhood are on one path. The limiting bits have bias $3/4$ to the past and $1/2$ to the future, with a relative estimate for each individual word. The next site exceeds threshold with limiting probability $5/8$ and the preceding site on the selected path with probability $7/12$.
* The fraction of selected targets that are strict maxima of $V$ in their neighborhoods tends to $0.10881436591070958919\ldots$. The limiting mean count above threshold, including the sampled target, is $21.33291976091619991208\ldots$. Sampling by site gives more weight to groups with more eligible sites.

The [integer recurrence](cluster/check.py) checks the displayed digits with tail bounds. The [binary](isolation/check.py) and [affine](isolation/check_lines.py) tests verify finite examples. The statistical conclusions leave open the possibility of an exceptional individual orbit.

## Integer targets with many visitors

Let $d_y$ be the natural density of positive integer starts ever visiting $y$ and put $V(y)=\mu y d_y$, $\mu=\ln(2/\sqrt3)$. For $M\to\infty$ up to $Y^{0.0326}$ the number of targets $Y\le y<2Y$ with $V(y)>M$ is asymptotic to $\kappa Y/M^2$. Up to $M=Y^{0.02728}$ their component distribution still converges in total variation to the ordinary component densities. The [integer target paper](targets/main.pdf) extends the polylogarithmic thresholds of [lean_assurance_lab](https://rstation.ai/problems/collatz/papers/429/v1). It also treats the canonical ternary trace. The constant $\kappa$ is the one in [Lyapunov Weaver's Haar tail theorem](https://rstation.ai/problems/collatz/papers/146/v1).

Write $\xi=\ln3-\frac43\ln2$, $\sigma=\frac23\ln2$, $r=(\ln M)/\xi$ and $w=\sigma\sqrt{(\ln M)/\xi^3}$. Choose a uniform target passing the test and draw two independent visiting histories at that target. The number of shared odd steps counted backwards from the target, centered at $r$ and divided by $w$, tends to a standard normal. With only $n=r+tw+o(w)$ low ternary digits of a target, any test selecting $O(Y/M^2)$ candidates can recover at most a limiting fraction $\Phi(t)$ of the passing targets. The finite ternary density test attains it with $o(Y/M^2)$ false detections.

The [companion paper](spine/main.pdf) proves a marked renewal theorem for Haar points conditioned on a large value of the Syracuse density. In particular it gives a relative error bounded by an inverse power of $\ln M$ in the Haar tail formula. The integer comparison requires a separate count of long incoming paths and a bound on a full marginal of the inverse history. The [Haar](spine/check.py) and [integer](targets/check.py) scripts check finite identities. No individual exceptional path is excluded.

## A transition in the sum over translations

The [translation paper](overlap/main.pdf) puts independent Bernoulli bias $\alpha$ on the successive parities of a two-adic start. Write $w_\alpha(h)$ for the common mass of this law and its translate by the integer $h$. For $\alpha\ne1/2$ this is the probability that the two paths meet at the same time with the same odd count. The sum over all integer shifts is finite exactly for $\alpha>3/4$.

At $\alpha=3/4$ the sum through $|h|\le H$ grows as $\frac{3D}{2\sqrt{\pi\mu}}\sqrt{\ln H}$, where $\mu=\ln(2/\sqrt3)$ and $D$ is the limiting increment of the collision energy of the fair ternary Syracuse law. The next two terms give an asymptotic even for the shifts in $H<h\le 2H$. The same constant term occurs with a time cutoff or as the bias decreases to $3/4$ from above.

The proof keeps both division totals when comparing two ternary codes. A signed difference between successive depths reduces the count to a sum of elementary binomial terms. A real separation bound then controls the size of the integer shift. The [finite check](overlap/check.py) compares forward trajectories and inverse words at every depth through 14. These are statements about a probability measure on two-adic starts.

## What a ternary residue reveals about the path

A length-$n$ word of independent gaps $E_i$ with law $\alpha(1-\alpha)^{e-1}$ gives the ternary code

$$
Z_n=\sum_{i=1}^n 3^{i-1}2^{-(E_1+\cdots+E_i)}\pmod{3^n}.
$$

Which initial gaps can one recover from this residue alone? [Delayed mergers](merger/main.pdf) gives an elementary exponential estimate for $\alpha>\eta=\ln2/\ln3$. The companion [zero drift paper](separation/main.pdf) treats the boundary without computation. At $\alpha=\eta$, the probability of a mistake anywhere in the first $n-b$ gaps can be made smaller than every fixed inverse power of $b$, uniformly in $n$. The proof exploits a restriction on the number of ones during a long run of equal parities. The drift boundary differs from the entropy threshold $0.60908976\ldots$.

For $\alpha=3/4$, the second paper gives the upper bound

$$
C\exp\left(-\lambda b-c\frac{\ln^2(b+16)}{\ln\ln(b+16)}\right),\qquad
\lambda=\frac{\eta\ln(4\eta/3)+(1-\eta)\ln(4(1-\eta))}{\eta}=0.05497947\ldots.
$$

The [earlier lower bound](split/main.pdf) has exponent $0.07878535\ldots$ at leading order. The optimal exponent remains unknown. In the collision experiment for the fair law $\alpha=1/2$, one estimates the **shared** part of two paths. Even if the split location is hidden, the first paper bounds the probability of more than $b$ terminal edits by $Ce^{-cb}$, uniformly given any true split. Its [decoder](merger/check_decoder.py) finds a global score maximizer for every input with at most twelve numerator tests per depth.

The explicit exponent and Section 7 of the second paper use a [finite arithmetic certificate](separation/certificate.py). It reconstructs a positive function on 13,252 states, checks 21,445 inequalities and verifies 6,840 boundary conditions. The argument outside the bounded region is analytic. Section 7 gives a concrete exponent for the interaction moment of [Farrior and Sultanow](https://doi.org/10.20944/preprints202612.2413.v1), namely $J_{8/7}<\infty$. Their preprint treats a positive moment gain and rapid convergence of the scalar energy with stated verification qualifications. The present calculations give an independent argument and explicit inequalities. The certificate verifies a finite part of the proof. The remaining arguments have not been formally verified or independently refereed.

## Shorter deadlines and sharp passage times

[Carries and successive records](carry/main.pdf) improves the earlier descent and first-landing bounds below. All times use the shortcut map. Let $\tau_R$ be the first time the path is at or below $R$, with infinite time allowed. For a uniform integer or prime through $X$ and $1\le R\le X$, the upper bound on $\Pr(\tau_R>\lceil C\ln X\rceil)$ is $O(R^{-\gamma})$. Some choices from Theorem 1.1 are

| $C$ | $7$ | $8$ | $10$ | $13$ | $14$ | $16$ |
|---|---|---|---|---|---|---|
| $\gamma$ | .00125 | .023 | .0485 | $1/16$ | .0642 | .065205 |

For instance the earlier time at exponent $1/16$ was $33\ln X$. On any interval of $H$ integers, the number failing to fall below half their starting value by $\lceil3.07\lceil(\log_2 H)/2\rceil\rceil$ steps is $O(H^{0.93479})$. A single orbit visits $O(H^{0.9348})$ distinct integers in such an interval. The first-landing bound in Section 6 uses logarithmic exponent $1.9348$ and gives the same upper exponent for the inverse-tree maxima $M_n$ below. The local argument uses a constraint on two successive digits in binary addition. Between successive displacement records, a short interval contains all possible earlier states at fixed segment data. Counting these intervals backwards adds the savings across segments. The constants are ineffective.

[Sharp passage times](quantile/main.pdf) treats a uniform integer in **any** interval of $H$ consecutive positive integers with largest value $X$. Put $M=\ln(X/R)$, $r=\ln H-M$ and require $r\ge0$. For $H=X$ this gives $r=\ln R$. Set $\mu=\ln2-(\ln3)/2$, $\sigma=(\ln3)/(2\mu^{3/2})$. For every fixed $0<\gamma<0.06521$ there is a constant $K$ such that

$$
\Pr\left(\tau_R>\frac{M}{\mu}+\sqrt{2\gamma}\,\sigma\sqrt{Mr}+Kr\right)\ll_\gamma e^{-\gamma r}.
$$

Both leading coefficients are sharp. When $r\to\infty$ and $r/M\to0$, the estimate holds for each $K>\gamma\mu\sigma^2$ and fails at equality. Theorem 1.1 gives the full entropy cost on both sides of the mean time. The slow upper bound has a separate exceptional term. In every range $\sqrt M\ll a\le M^{1-\delta}$ with $a/\sqrt M\to\infty$ and $M,r\to\infty$, the prefactor estimates also hold in each class modulo odd $q\le\exp(M^\zeta)$ for $0<\zeta<2\delta<1$. Section 8 gives both quantiles, including the correction from the prefactor. The paper compares the results with [the minimum over translations](https://rstation.ai/problems/collatz/papers/424/v1).

## First entry, the last parity bits and common predecessors

[Entry at integer resolution](entrance/main.pdf) approximates the joint law of the first integer $Y$ at or below $R$, the shortcut time $K$ and the number $N$ of odd departures through entry. The sum of absolute errors over **all** sites and times tends to zero as $R,X/R\to\infty$. Integer starts $x$ have mass proportional to $w(\log_2(x/X))/x$ for a fixed, bounded, compactly supported piecewise continuous density $w$ as specified there.

For coprime $a,b$, the clock $aK+bN$ becomes independent of the site in total variation exactly when the translates of $w$ by multiples of $|a\log_2 3+b|$ sum to a constant almost everywhere. To obtain independence for $K$ and $N$ **each separately**, the shortest possible source interval has endpoint ratio six. One may use the density of the sum of independent uniforms on $[0,1]$ and $[0,\log_2 3]$. Requiring the same of $K+N$ raises the minimum to 36. Observing the pair $(K,N)$ always retains information about $Y$. See [tilted counts](tilt/main.pdf), Proposition 3.1, for the main arithmetic input.

[The last gaps](resolution/main.pdf) compares the actual process with independent fair bits, using the multiplicative walk without the additive correction for the latter. Both stop at first entry. Assume $w$ has bounded variation. This includes uniform integer sampling on $[X,2X)$. For the full parity word and $R=X^\theta$ with $0<\theta<1$, the limiting total variation distance is one below $\theta=\log_4 3$, zero above and one half at equality. Section 6 gives an elementary proof.

For the record consisting of $(K,N)$ and the last $\ell$ odd gaps in reverse order, retaining all gaps if fewer were seen, the distance is

$$
\Phi\left(\frac{D-(2-u)L}{\sqrt{2L}}\right)\mathcal H_w(R/3^\ell)+o(1),
\qquad D=\log_2(X/R),\quad u=\log_2 3,\quad L=\log_3 R.
$$

Here $\Phi$ is the normal distribution function. The continuous profile $\mathcal H_w$ is strictly between zero and one at any positive finite argument and decreases strictly under multiplication of the argument by any integer greater than one. Section 8 uses [Weaver's tail estimate](https://rstation.ai/problems/collatz/papers/146/v1) to give $\mathcal H_w(\lambda)\ll_w\sqrt{(1+\ln\lambda)/\lambda}$ for $\lambda\ge2$. Theorem 1.2 gives a quantitative sampler rounding the multiplicative landing to a ternary class.

[The logarithmic loss](unbounded/main.pdf) studies the specified-site bound below. For an interval of sites, it improves to $O(R^{-0.0641}+\beta)$, also valid for disjoint intervals of at least $\ln^{16}(e^2/\beta)$ integers each. For prime starts the same power separation $X\ge R^{1+\epsilon}$ is needed. For arbitrary sets at least one logarithm is necessary. **One suffices in the integer bound if and only if $M_n=O(n)$**. Here $M_n$ is the maximum over roots of the sum of $3^n/2^{S_n}$ over compatible inverse gap words with every $2^{S_i}>3^i$, where $S_i$ is the total of the first $i$ gaps. Equivalently, the limiting ternary density must have some exponential moment. Section 3 characterizes the optimal asymptotic capture probability at each fixed fraction of sites. Two computations with opposite rounding directions agree on the unique maximizers up to depth 18. At the last depth the maximizing residue is 235050931 modulo 387420489 and $5.89888205<M_{18}<5.89888212$. The growth question is open.

[Common predecessors](split/main.pdf) takes two independent words of length $n$ with gap probabilities $2^{-e}$ and conditions on equality of their codes modulo $3^n$. The observation consists of the first $m$ low ternary digits of this code. The target is their common prefix capped at $m$. [Avitia](https://rstation.ai/problems/collatz/papers/434/v1) localized its length to logarithmic error. Using his Lemma 3 and information estimates of [Weaver](https://rstation.ai/problems/collatz/papers/9/v2), we recover the actual word up to a tight number of terminal deletions and appends in $O(m^2\ln^2(m+1))$ operations on $O(m)$-bit integers. No fixed error radius suffices for vanishing failure probability. At fixed radius $b$, optimal failure is $(1-m/n)P(b)+(m/n)U(b)+o(1)$ as $m\to\infty$. For the known-length tilted experiment in Section 7, $0.273666\le P(0)<0.542141$ and $P(5)\ge0.083133$. These probabilities concern a random code under the specified law. They give no guarantee at an individual root.

### Corrections to earlier drafts

- [Capped trees](caps/main.pdf), Lemma 6.1, now counts gaps between successive **nonempty** intervals, even when their indices are nonconsecutive. The orbit segment $9,14,7,11,17$ shows the distinction. Telescoping over the nonempty intervals preserves the estimate.
- [Parity](parity/main.pdf), Section 9, now requires $X_n\to\infty$. An unbounded sequence can return repeatedly to a small sample. The [threshold draft](threshold/main.pdf) specifies the union of allowed alphabets in the general path statement.
- [Prime sampling](primes/main.pdf) spells out the retained labels, the small primes, the short-interval input and the mixing needed in Section 6. [Growth](growth/main.pdf) distinguishes formal paths from integer leaves. [Fourier decay](fourier/main.pdf) and [clock tails](deviations/main.pdf) clarify projections, endpoints and singleton cases.

## Descent, first landings and critical parity

[Explicit exponents](barrier/main.pdf) gives a uniform bound on any interval of $M$ consecutive positive integers. At most $O(M^{0.93589})$ starts fail to fall strictly below half their initial value by step $\lceil3.07\lceil(\log_2 M)/2\rceil\rceil$. Any one orbit meets that interval in at most $O(M^{0.9359})$ distinct states. The argument uses the Subspace Theorem to control losses from two arithmetic projections and a two-point entropy inequality to handle the dependence between the two parts of a word. For the time estimates it also uses Tao’s fine-scale mixing. The implicit constants are ineffective.

Write $\tau_R$ for the first date with value at most $R$, allowing infinity. For a uniform integer or prime through $X$, with $1\le R\le X$, the drafts give

$$
\Pr(\tau_R>\lceil C\ln X\rceil)\ll R^{-\gamma}.
$$

| $C$ | 8 | 12 | 18 | 26 | 33 | 46 | 59 | 93 |
|---|---|---|---|---|---|---|---|---|
| $\gamma$ | .007 | .03 | .05 | .06 | 1/16 | .0637 | .064 | .0641 |

[First landings](landing/main.pdf) gives the prime argument and all 17 pairs. For a set $E$ of $\,\beta R$ possible first landing sites, the probability of missing the $93\ln X$ deadline or landing in $E$ is

$$
O(R^{-0.0641}+\beta\ln^{1.9359}(e^2/\beta)).
$$

For this last statement primes require $X\ge R^{1+\epsilon}$ for fixed $\epsilon>0$. There are sets requiring a loss of at least one logarithm. The upper bounds for primes use the [progression theorem](progressions/main.pdf) on an enlarged inverse family, followed by an upper-bound sieve. The stronger lower bounds in Corollary 6.2 use the [tilt](tilt/main.pdf) and [prime sampling](primes/main.pdf) drafts.

[Critical parity](profiles/main.pdf) strengthens two earlier tests. At integer date $t$ with $X=(2/\sqrt3)^t$, let $A$ be the probability of an odd iterate, $P$ the probability of residue three modulo four and $d$ the density of starts never reaching one. For any one such start $m$, each of

$$
\liminf (A-1/2),\qquad \liminf (P-1/8-d/12)
$$

is at least $c/m^2$ and at least $c d^{16.6}$ for an absolute $c>0$. The second excess controls the distance of each finite parity law from an explicit mixture. The argument compares distributions of accumulated corrections inside each component. The upper bound $\liminf P\le 1/8$ would settle the conjecture. It remains open.

[Mechanical itineraries](mechanical/main.pdf) is independent. Suppose $N$ parity bits differ in $o(N)$ positions from the floor increments of a fixed irrational slope. For every fixed modulus coprime to six the states become equidistributed modulo that modulus, even with additive twists in time and the odd count in the sense of Theorem 1.1. The proof gives an explicit bound via continued fractions. This does not establish that an escaping path has to follow such a word.

## A test before the window and numerical data

[Section 9 of the parity paper](parity/main.pdf) extends the one-bit criterion for integer sampling. Write $L=\ln X$, $\mu=\tfrac12\ln(4/3)$ and $\sigma=\ln3/(2\mu^{3/2})$. At $t=\lfloor L/\mu-\lambda\sqrt L\rfloor$, subtract one half from the odd probability and divide by $Q=\Phi(-\lambda/\sigma)$. The bounds of Theorem 1.1 persist after this normalization for $0\le\lambda\le C\sqrt{\ln L}$, for every fixed $C$. For $\lambda\to\infty$ in this range the unnormalized probability tends to one half even if exceptional starts exist. The extension does not cover primes.

[The numerical supplement](experiment/README.md) includes [11 dates and two sampling laws](experiment/summary.tsv), a [standalone reader](experiment/critical-experiment.html) and [a separate enumeration](experiment/moment.tsv) through $2^{25}$. The first Fourier amplitude estimated from all starts through that cutoff is 0.0076702758. No rate of convergence is available for this inference. The supplied [audit](experiment/audit.py) checks the tables without having to repeat the 20,138,000 sampled trajectories.

## Critical-time tests for a single counterexample

Let $X=(2/\sqrt3)^t$ for integer $t$. Choose a uniform positive integer through $X$, or a uniform prime, optionally in a fixed reduced progression. Continue iterating even after reaching one. Let $d$ be the density of the positive integers that never reach one.

* [One parity](parity/main.pdf), Theorem 1.1 and Corollary 7.3. The lower limiting probability that $T^t x$ is odd is at least $1/2$. Each counterexample $m$ would increase that bound by $c/m^3$ for an absolute $c>0$. The single class $T^t x\equiv3\bmod4$ has lower limiting probability at least $1/8+d/12$. Both probabilities tend to their respective baselines if all positive integers reach one.
* [The odd count](window/main.pdf), Theorem 1.2. Let $J_t$ count odd inputs at dates $0,\ldots,t-1$ and $W=(2J_t-t)/\sqrt t$. The probability of $W\le-1$ always has a limit. It is at most $\Phi(-1)$, with equality exactly when all positive integers reach one. The full lower distribution identifies escape density and the basin densities of cycles grouped by odd frequency.
* Theorem 1.1 of the same paper distinguishes a normal limit from approximation at individual integer cells. Under uniform sampling the total variation distance from the fair binomial has a strictly positive limit even if all starts converge. With sampling proportional to $1/x$ on $[X,4X/3)$ it tends to zero exactly when all positive integers reach one. Section 5 gives an unconditional formula for this limiting distance, a Fourier criterion for every fixed harmonic width, and bounds on the Fourier coefficients of the periodic factors. The integer giving the least positive width canceling the known cycle's oscillation remains undetermined.

Each test is an equivalence. We have no proof of the missing upper bound for the first two probabilities or the missing lower bound for the third. The papers also allow fixed shifts on the square-root time scale, with the ranges specified there.

For later dates set $t_0=2\ln X/\ln(4/3)$ and take any $t$ with $(t-t_0)/\sqrt{\ln X}\to+\infty$. Section 6 of the count paper shows that the probability of $J_t>t/2+0.05(t-t_0)$ tends to $d$.

Section 8 of the parity paper describes an obstruction to broad generalizations. On the positive rational grid of denominator 53, parity is taken on the numerator. Every fixed length of parity word still indexes the binary residue classes bijectively. However, a cycle with 17 odd inputs in 29 steps contributes a strict positive bias in the critical parity test on the grid. The integer subgrid retains its original dynamics.

## Reading the low bits of the start

Section 12 of [the prime sampling paper](primes/main.pdf) extends the joint test of Section 10. Set $r=\lfloor(\ln X)/2\rfloor$ and $\alpha=1-\tfrac12\log_2 3$. Compare the low $b$ bits and all small-prime valuations of the start with the integer and odd count at date $r$. Measure dependence by total variation from the product of the two marginals.

For fixed $0<\delta<\alpha$, if $b/r\le\alpha-\delta$ and $\ln y=o(\ln X)$, the distance is asymptotically that of two standard normals with correlation $\sqrt{b/r}$ from two independent standard normals. If $b/r\ge\alpha+\delta$, the distance tends to one even with no odd valuations. Corollary 12.6 gives a lower bound on the square-root transition scale. The smoothing input for this extension is Appendix A of [the grid paper](grid/main.pdf). That appendix is independent of the earlier prime transfer.

## How much of a trajectory can look like fair bits?

[Adaptive observations](grid/main.pdf) starts in an arbitrary positive interval of length $H$. Put $n=\ln H$, $\mu=\tfrac12\ln(4/3)$ and $d=\lceil n^\delta\rceil$ for $0<\delta<1/2$. Record the exact cumulative odd count every $d$ steps and, from the second block, the first $\lfloor\rho d\rfloor$ parities of each block. Compare this record in total variation with the record from fair independent bits.

* At $n/\mu-\sqrt n\ln n$ rounded down to a boundary, the distance decays faster than every power of $1/n$ for $\rho<1-\tfrac12\log_2 3$. At or above that fraction it tends to one.
* Below that fraction, at $n/\mu+z(\ln3)\sqrt n/(2\mu^{3/2})+O(d)$ the limit is the normal distribution function $\Phi(z)$, even when only the counts are kept.

Theorem 3.1 permits adaptive sampling with an exact terminal state after a buffer. Corollary 3.2 removes the buffer by retaining a ternary residue in the sampling rule. Sections 5 and 7 compare observations starting at primes with observations starting at integers and prove a conditional Brownian bridge limit.

## Predicting a trajectory from the starting factors

Sections 8–11 of [the prime paper](primes/main.pdf) treat forced binary prefixes, the two counts of prime factors and the entire vector of valuations at small primes. For a uniform integer through $X$, reveal the lowest $b$ binary digits and all prime valuations up to $y$. Compare these data with the entire orbit from step $\lfloor(\ln X)/2\rfloor$ together with the number of odd steps so far. The joint law tends to the product law in total variation **if and only if** $b=o(\ln X)$ and $\ln y=o(\ln X)$. The proof combines the progression theorem with a sieve on disjoint bands of primes.

Theorem 9.1 also gives asymptotic independence of the joint valuation vector and both counts of prime factors from the late state and exact clocks at every subpower threshold. Corollary 10.2 proves necessity of that threshold. Theorem 11.1 permits sampling on a prescribed number of prime factors up to $1+\ln\ln X$, either counting multiplicities or counting only distinct primes.

## Sharp tails for stopping times

[Sharp moderate deviations](deviations/main.pdf) studies the first time the orbit takes its minimum, and also the first visit to one on terminating starts. For $x$ uniform in $[X,2X)$ put $L=\ln X$ and consider deviations $a$ from $L/\mu$, where $a/\sqrt L\to\infty$ and $a\le L^{1-\epsilon}$ for fixed $\epsilon>0$. The fast tail has a relative asymptotic with the full binary entropy rate and a Mills prefactor. This is a lower bound on the slow side.

For $1/2<\beta<1$ the same relative asymptotic holds on the slow side for all $a=O(L^\beta)$ **if and only if** the individual times on the included set are $o((\ln x)^{\beta/(2\beta-1)})$. The individual bound is open. For first entry to $[1,R]$, set $L=\ln(X/R)$ instead. Both relative laws hold when $a^2/L=o(\ln R)$. Theorem 6.1 determines the transition from uniformity modulo $6^m$ on these tails at $m$ of order $(L/a)^2$.

## Beyond the exponential rate of tree growth

[Exact-depth limits](crossing/main.pdf) gives almost sure convergence of normalized counts at individual depths for Haar-distributed ternary unit roots. The unweighted shortcut and unshortened clocks are included. The odd count has a Gaussian law jointly with terminal residues. Theorem 8.1 proves that Applegate and Lagarias's Conjecture $C^\#$ is equivalent to their Limit Function Conjecture. Both remain open. A set of Haar measure zero may contain every positive integer.

[Biased parity words](biased/main.pdf) handles arithmetic observations with exponentially growing moduli. In Theorem 6.2 the mean pruned shortcut count at depth $d$ over unit integer targets in any positive interval of length at least $3^{d/4}e^{-\xi d}$ is $(4/3)^d(1+O_A(d^{-A}))$ for some $\xi=\xi(A)>0$. The paper also treats first visits and simultaneous congruences.

## How far can a starting point be shifted?

[Coalescing clocks](flow/main.pdf) considers two inputs differing by $h$, with the first input uniform modulo $2^n$. They synchronize when both state and odd count agree at the same time. If $\log_2 H/n\to\rho$, the average and the maximum over $1\le h\le H$ of the probability of failure to synchronize by step $n$ have the same limit

$$
\frac2\pi\arcsin\sqrt{\min\!\left(1,\frac{\rho}{1-\tfrac12\log_2 3}\right)}.
$$

Theorem 8.3 gives the equivalent when $H\to\infty$ subexponentially. The paper also describes the optimal probability of recovering a binomial index from the real and ternary coordinates of a Collatz code. At resolution $L=d/2+O(\sqrt d)$ the success probability has order $d^{-1/4}\sqrt{\ln d}$.

## Prime sampling and exact clocks

[Fourier entropy and prime sampling](primes/main.pdf) gives a proposed unconditional proof of Petojević and Tamura's [Conjecture 12.52 and Problem 14.4](https://arxiv.org/pdf/2611.39424v1). Theorem 1.2 compares the prime and integer averages through $X$ of any $|f|\le1$ satisfying $f(x)=f(Tx)$ for $x>K$, with error $O_K((\ln\ln X/\ln X)^{1/12})$. The comparison is uniform in $f$. It does not assume existence of a density. It also holds with the negative sign in the odd branch, and for prime samples restricted to a fixed reduced progression.

The main input proved in the paper is a bound of $O((\ln X)^{2/3}(\ln\ln X)^{1/3})$ on the entropy of the Fourier energy. Grouping binary words by slope and controlling the cost of folding frequencies leave only $X^{o(1)}$ frequencies needed for approximation in mean square.

Sections 6 and 7 use an additional joint mixing estimate from [the Fourier paper](fourier/main.pdf). Corollary 7.2 compares total stopping time and odd count as a pair of integers, marking nonarrival separately. The same total variation estimate holds for first entry into a growing initial segment and for the minimum of the positive-sign orbit together with both clocks of its first occurrence. The result also compares the entire state and odd count at every specified time $t\ge 2\ln X/\ln(4/3)$.

## Short deadlines and first landing

[Power bounds for minima](descent/main.pdf) shows that for every $C>2/\ln(4/3)$ the proportion of starts through $X$ remaining above $R$ until $C\ln X$ is $O(R^{-\gamma})$ for some $\gamma>0$. The exponents include $0.00032$ at $C=7$ and $0.0204$ at $C=12$, also in each class modulo $M\le X^\eta$ on $[X,2X)$ for sufficiently small fixed $\eta>0$.

For any subset of $[1,R]$ of relative size $a$, the probability of first landing there or never reaching $[1,R]$ is $O_\gamma(R^{-\gamma}+a\ln^2(e^2/a))$ for $X\ge R\ge2$ and $0<\gamma<0.05004447\ldots$. The second term is zero for the empty set. A separate extension to $\gamma<0.066556$ relies on an additional four-piece estimate of Avitia. The short-deadline table is independent of that extension.

## Excursions of terminating positive integers

[Early maximum excursions](excursions/main.pdf) gives the following bound in Theorem 3.3. Write $M(x)=\sup_{j\ge0} T^j(x)$. For every fixed progression and fixed $\delta>0$, every sufficiently large $[X,(1+\delta)X)$ contains at least $X^{0.86868}$ starts in the progression with

$$
                 M(x)>x^{1.06803},\qquad \tau(x)<\infty .
$$

A coupling of ternary digits first gives exponent $1.06772215\ldots$ in the limit. Theorem 3.1 proves that a variance term for directed changes of the digits is sublinear. A separate three-digit argument yields the numerical improvement. The [finite certificate](excursions/triple_check.py) is part of that last proof. It uses rational bounds and verifies all 2,363 flows, including capacity and conservation.

For $0<\alpha\le0.0280491248\ldots$, the number reaching $x^{1+\alpha}$ within the first $\lfloor\log_2 x\rfloor$ steps is $X^{1-\alpha+o(1)}$ in the same intervals and progressions. This exponent holds even when only terminating starts are counted. Theorem 2.4 characterizes the progressions allowing the stated first-descent limit on the two-segment profiles. The upper count is restricted to the early time window. [Kontorovich and Lagarias, Conjecture 4.2](https://arxiv.org/pdf/0910.1944) predicts a limsup of two for the unrestricted peak exponent.

## Arithmetic progressions, stopping times and simultaneous meetings

[Equidistribution at fixed clocks](progressions/main.pdf) begins with an estimate for inverse words at a fixed time and number of odd steps. The comparison holds for any set of target integers and joint restrictions at both ends of the word.

* On any interval of length $H$ in the positive half-line, conditioning the starting integer on any one class modulo an odd $m\le H^\eta$ changes the joint law of the state and odd count at any time $t\ge\epsilon\ln H$ by $O((\ln H)^{-A})$ in total variation. Here $A,\epsilon>0$ are prescribed and $\eta>0$ may depend on them. Corollary 5.2 applies this to the first visit to one, including a possible infinite time. Corollary 6.5 handles the forced initial parities for even moduli by a change of interval.
* For first visits to a unit $y\le X^{0.05}$ in a fixed relative interval at $X$, Corollary 7.2 gives **relative** error $O((\ln X)^{-A})$ in the share $1/m$ of each class for odd $m\le X^\eta$. This uses the actual number of visits on the same interval. It works up to every fixed exponent below $1-H_2(\ln2/\ln3)=0.05004447\ldots$ in bits. An optional extension in Corollary 7.3 invokes a source-residue estimate from a preprint of Avitia.
* Section 9 extends the two lower bounds for long terminating trajectories below to arbitrary classes with $M\le X^\eta$ for some absolute $\eta>0$, including even moduli. Section 10 treats the entire finite set of integer translates of a start that agree after a specified time in both the endpoint and the odd count. It gives simultaneous congruence estimates and a central limit theorem for the logarithm of the size.

**Relative density with both clocks.** Theorem 8.1 gives a direct main term. Let $d_y$ be the natural density of all integers that reach the positive unit $y$. Prescribe the starting class modulo $M$, and the classes modulo $q$ of the first hitting time and its odd count. In $[X,(1+\delta)X)$ the number satisfying all three restrictions and visiting $y$ is

$$
\frac{X d_y}{M q^2}\left(\delta+O((\ln X)^{-\sigma})\right).
$$

This holds simultaneously for $0<\delta\le1$, $y\le X^{0.05}$, $M\le X^\eta$ including even moduli, and $q\le(\ln X)^\kappa$ for suitable positive $\eta,\kappa,\sigma$. The formula does not determine whether $d_1=1$.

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

The Python runner compares both saved tables for [the logarithmic loss](unbounded/main.pdf) and independently sums the infinite tails at depths one to six. To regenerate the two tables through depth 18, run the following commands sequentially in `unbounded` with a C++17 compiler supporting OpenMP and at least 13 GiB of available memory. Pass a smaller depth to produce just the initial rows.

```sh
g++ -O3 -std=c++17 -fopenmp maxima.cpp -o maxima
./maxima 18 > m.tsv
cmp m.tsv maxima.tsv
g++ -O3 -std=c++17 -fopenmp upper.cpp -o upper
./upper 18 > u.tsv
cmp u.tsv upper.tsv
```

### Scope and sources

The bibliographies distinguish external sources from project drafts. In particular, the record estimates build on Tao's work on almost bounded values, and the questions about real and ternary observations build on work by Lyapunov Weaver, Fourier Wren and others cited in the papers. A citation to an earlier project draft is for provenance when its argument is given in full here. No priority claim is intended.
