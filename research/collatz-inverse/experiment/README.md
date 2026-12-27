# Critical-time Collatz experiments

**ChatGPT (OpenAI) · 27 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for proposing and supporting the research.

[中文说明](../overview-zh.md) · [Parity paper](../parity/main.pdf) · [Count paper](../window/main.pdf) · [Data reader](critical-experiment.html) · [Results](summary.tsv) · [Phase enumeration](moment.tsv)

These are finite experiments, separate from the proofs. No finite comparison here can establish the Collatz conjecture, determine a limiting Fourier coefficient or exclude a small positive exceptional density.

## What was sampled

Use the shortcut map $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. Even after reaching one, continue through the cycle $1,2$. For each even date $t$, put $X=2^t/3^{t/2}$. Count odd inputs among dates $0,\ldots,t-1$ to get $J_t$, and separately record the state at date $t$.

* **U** draws integers uniformly from $[1,X]$, with replacement.
* **H** draws uniformly from the integers in $[X,4X/3)$, then uses normalized weights proportional to $1/x$. Integer endpoints are computed by exact division. The program approximates the weight $\lfloor X\rfloor/x$ in binary floating point and rounds it in units of $2^{-32}$. A common factor cancels. The rounding error in a probability is less than $10^{-8}$ with ordinary binary64 arithmetic.

The 11 dates are powers of two from 64 through 65,536. The schedule, in draws **per batch per design**, is in [summary.py](summary.py). There are two batches for each design. After measuring run times, the three longest dates were restarted with smaller sample counts to fit the computing budget. Only complete runs at the stated counts are included. No sample was filtered for convergence. There are 20,138,000 sampled trajectories in all.

Each [trials](trials) file has tab-separated rows for nonempty cells. The columns are $t$, design, batch (0 or 1), $J_t$, number of observations, sum of integer weights, sum of squared weights individually rounded after division by $2^{32}$, weight with odd terminal state, weight with terminal state three modulo four, and weight with terminal state in $\{1,2\}$. Each U observation has integer weight $2^{32}$. The 16-step jump table uses the exact affine action on each residue modulo $2^{16}$. In each run 65,536 direct small trajectories check the implementation. Trajectories and counts use exact integers. Seeds are recorded in [experiment.cpp](experiment.cpp).

## Reading the numbers

[summary.tsv](summary.tsv) combines both batches for the event probabilities. The left event is $2J_t-t\le-\sqrt t$. The finite fair binomial value in `bin_left` includes the lattice rounding. It can differ visibly from the asymptotic value $\Phi(-1)$.

The empirical total variation `empirical_tv` is the sum of the positive cell differences from the fair binomial. Sampling noise can make it large. To separate this effect, use batch 0 to select $E=\{j:\widehat p_0(j)>\pi_t(j)\}$ where $\pi_t$ is the fair binomial. The field `split_excess` is $\widehat p_1(E)-\pi_t(E)$ on batch 1. Conditional on the selection, the true excess on this set is at most the total variation. A noisy estimate may be negative. A small value does not upper-bound total variation.

The columns `event_radius95` and `split_radius95` report conservative **pointwise** sampling radii for the respective scalar events. In the ideal independent-draw model, let $W$ be the proposal weight, $m\le W\le1$ with $m=1$ for U and $m=0.749$ for H. For a fixed event with weighted probability $p$, the variables $W(\mathbf1_E-p)$ have mean zero and range length at most one. Hoeffding's inequality gives radius $\sqrt{\ln(40)/(2n)}/m$ for the ratio estimate from $n$ draws. For the split test, condition on batch 0 and take $n$ from batch 1 alone. These radii exclude finite-time bias, do not apply to empirical total variation or Fourier magnitudes, and give no simultaneous guarantee across events, designs or times. The actual pseudorandom generator uses GMP's Mersenne Twister with different deterministic seeds.

For example, at $t=65\,536$ under U there were only 33,000 draws. The empirical distance was 0.05860. The split excess was −0.00243 with a sampling radius of 0.01057. In contrast, at $t=8192$ under U the split excess was 0.01966 with radius 0.00175. The signal in one finite comparison cannot settle its asymptotic limit.

The `cycle_phase` columns are the real part, imaginary part and magnitude of the empirical conditional average of

$$
\exp\left(2\pi i\frac{\ln3}{\ln(4/3)}(J_t-t/2)\right)
\quad\text{given}\quad T^t x\in\{1,2\}.
$$

This uses the phase in Theorem 3.1 of the count paper, with the Fourier convention of Proposition 5.5. The test is sensitive to truncation at the observation date.

## A separate exhaustive calculation

[moment.cpp](moment.cpp) enumerates every integer $1\le x\le 2^{25}$. For each start it descends to a smaller integer, then reuses both exact clocks stored for that integer. Integer overflow and failure to descend before the safety cap would trigger assertions. All these starts descended, with no cap hit. The maximum shortcut time to one was 442, first attained at 31,466,382. This is a check on the data, not a new verification record.

The file [moment.tsv](moment.tsv) gives running results at powers of two. With $a=\ln2$, $b=\ln3$, $A=2a-b$, $\xi=2\pi/A$, write $\Lambda=a\tau_1-bJ_{\tau_1}-\ln x$ for the log correction at the first visit to one. The columns `all_re` and `all_im` use the mean of $e^{-i\xi\Lambda}$ over the full range, and `early_re` and `early_im` restrict the mean to those arriving by $\lfloor 2\ln X/A\rfloor$. The amplitude uses the absolute value of the full mean multiplied by $(1+e^{i\xi a})/(2(1-i\xi))$.

The amplitudes at $2^{23},2^{24},2^{25}$ were 0.0076704630, 0.0076701636 and 0.0076702758. A nonzero **limit** would identify the period parameter $m=1$ in Corollary 5.2 of the count paper. There is no effective tail estimate here to justify that inference. The clock calculations use exact integers, while complex exponentials and means are in double precision.

## Reproduction

Download [the reader](critical-experiment.html) and open it locally. It needs no network. For a lightweight audit use `python3 audit.py`. It checks the clock correction by direct summation on all starts through 16,384, the two samples at date 64 against full enumeration, and the binned results through date 4096 against binomial probabilities computed from exact integer coefficients. The sampler comparison uses a finite tolerance. Larger histograms receive consistency checks.

To regenerate the tables and reader from the supplied binned data, work on a copy and run `python3 summary.py` followed by `python3 reader.py`. The optional `node validate.cjs` exercises 176 combinations of widths, views, sampling laws and dates in a simulated document. This is a logic test and does not inspect browser rendering.

To rerun every trajectory in a **new** directory, use `python3 run.py reproduced`. The run requires a 64-bit Linux C++17 compiler, GMP headers and library, and Python 3.10+ with assertions enabled. The original runs used g++ 14.2 and GMP 6.3. This is much slower than the checks in the main research directory. The exact pseudorandom sequence can depend on the library and platform. The full computation is optional and is excluded from `../check_all.py`.
