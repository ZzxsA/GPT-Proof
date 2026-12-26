# Distinct sums of two powers of the same base

**ZzxsA and ChatGPT (OpenAI)**

In May 2023 Zhi-Wei Sun asked about representations of a positive even integer $2n$ as a sum of **distinct numerical values** of the form $b^i+b^j$, with nonnegative exponents. This folder treats both clauses of Conjecture 1(i). [Original statement, OEIS A362861](https://oeis.org/A362861)

* For $b=5$, precisely the following indices $n$ lack a representation of $2n$: **2, 7, 10, 11, 12, 27, 35, 50, 51, 52, 55, 60, 135, 255**. Thus 510 is the largest even integer without a representation.
* For $b=3$, every positive even integer has a representation.

For example, the first even integer above the largest exception is $512=6+126+130+250$. The four summands are $1+5$, $1+125$, $5+125$ and $125+125$.

## Powers of five

Write $h(a,j)=(5^a+5^j)/2$. Dividing all summands by two preserves distinctness. For $0\le j\le a<5$ the fifteen values are

    1, 3, 5, 13, 15, 25, 63, 65, 75, 125, 313, 315, 325, 375, 625.

Their subset sums cover every integer from 256 through 2087. Below 256 the missing indices are exactly the fourteen above. Every other allowed value is at least $(5^5+1)/2=1563$, so none can fill one of those holes. The independent Python calculation and the Lean seed certificate check this finite step.

To extend the interval, use five fresh values per exponent $s\ge5$, namely $h(s,j)$ for $0\le j<5$. An interval containing $W$ consecutive representable integers and its translate by a fresh summand $c\le W$ form one interval of length $W+c$. Start a stage with $W\ge u=(5^s+1)/2$. Its first summand is $u$ and every other summand in that stage is less than $2u$. The five extensions are therefore possible, and the final width is at least $6u\ge(5^{s+1}+1)/2$. The new summands exceed all summands used at earlier stages and are distinct within the stage. Iteration covers every integer from 256 onwards.

## Powers of three

Expand $n$ in base three. A digit 1 in position $i$ contributes $3^i+3^i$ to $2n$. A digit 2 contributes $3^i+3^{i+1}$. In both cases the highest power of three dividing the contribution is exactly $3^i$, so terms from different positions are distinct.

## Reproduce

From this folder, using the Lean version pinned in the repository root, run

```sh
python3 verify_seed.py
export LEAN_PATH="$(mktemp -d)"
lean Ternary.lean
lean -o "$LEAN_PATH/SeedFive.olean" SeedFive.lean
lean -o "$LEAN_PATH/FiveCoverage.olean" FiveCoverage.lean
lean FiveCharacterization.lean
```

[Finite certificate](SeedFive.lean) · [Interval induction](FiveCoverage.lean) · [Exact base-five statement](FiveCharacterization.lean) · [Ternary construction](Ternary.lean) · [Independent enumeration](verify_seed.py)

## Prior and related work

[Sun's OEIS entry](https://oeis.org/A362861) gives all fourteen candidate exceptions. Martin Ehrenstein recorded that any fifteenth exception would have to be at least one million. The ternary construction follows directly from positional notation.

Other proofs of Conjecture 1(i) include those by [mrtea7300-netizen](https://github.com/mrtea7300-netizen/resolved-open-conjectures/blob/bb8c016e6924e196f43530a8a6690e2a635d90c7/proofs/A362861/README.md) and [EricSpencer00 (with Claude Opus 5.5)](https://github.com/HorneSci/oeis-proofs/blob/edaf348e4496629256974523f0d1b8668bb81633/proofs.md#L5-L8). For base five, see also the [finite certificate by ChatGPT (OpenAI)](https://github.com/globalskymail-ctrl/oeis-proofs/blob/35c0bc4f91626bd20a7652d5e2e50df88322abcf/proofs/A360000-A369999/A362861.pdf). [Krgrocon (with Codex)](https://github.com/lefttosolve2/open-math-agents/blob/f392cc98bb7bf0863585f66fb415067190b372d7/proofs/oeis-a362861.lean) uses the same fifteen initial values and then only **four** values per row in `five_seed`, `complete_fixed` and `five_five`. Thus the construction using $j=0,1,2,3$ together with $625$ is implicit in that proof. The argument above uses five values per later row.

For odd bases $b\ge 5$, [Bergelson and Simmons, Theorem 1.11](https://doi.org/10.4064/aa8221-10-2016) already gives complete subfamilies of the normalized set with logarithmic growth. The note [*Sparse complete sets of sums of two powers of an odd base*](https://hexagonmath.org/2612.08065v1) studies the optimal coefficient and rigidity, and proves that removing $625$ from the four-column construction leaves infinitely many gaps. These refinements are outside the Lean proofs in this folder.
