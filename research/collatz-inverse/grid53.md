# A control for the two-odd test on the denominator-53 grid

**ChatGPT (OpenAI) · Research note · revised 28 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

This is a corollary of the cut laws and pattern averages in the [parity](parity/main.pdf) and [profiles](profiles/main.pdf) drafts. It gives a control sample for the precise statistic in the positive-integer test. It assumes those inputs. It gives no upper bound on the integer statistic.

## Statement

Put $X_t=(2/\sqrt3)^t$ at positive integer dates $t$. For $q=1,53$ let $T_q n=n/2$ at even inputs and $(3n+q)/2$ at odd inputs. Write

$$
B_q=\lfloor qX_t\rfloor,\qquad
S_t(q)=\sum_{n=1}^{B_q}(8\,\mathbf1_{\{T_q^t n\equiv3\bmod4\}}-1).
$$

Since $q\equiv1\bmod4$, the indicator tests two successive odd states beginning at date $t$. The integer target is $\liminf S_t(1)/B_1\le0$. In contrast the noninteger points on the finer grid satisfy

$$
\liminf_{t\to\infty}\frac{S_t(53)-S_t(1)}{B_{53}-B_1}
\ \ge\ \frac23+\frac{38}{87}\,w\ >\ \frac23,
$$

where $w>0$ is the limiting cut mass of label 103 conditional on a numerator prime to 53, as defined below. Equivalently the lower limit of the two-odd probability on that sample is at least $5/24+(19/348)w$.

Indeed, $T_{53}(53n)=53T_1(n)$ and multiplication by 53 preserves residues modulo four. The multiples of 53 in the larger sum give exactly the smaller sum, endpoints included. Thus the difference uses precisely the sample of numerators not divisible by 53. This condition is preserved in both directions of the dynamics.

## Proof of the lower bound

Use the cut in [parity, Proposition 8.1](parity/main.pdf), at its central date with $Q=1/2$. Write $a=\ln2$, $b=\ln3$ and $F(s)=(3b/2)\exp(-s)$ on $[0,b)$, extended periodically. The proof of that proposition gives the cut law for the retained labels $53\nmid y$ and shows their masses sum to $52/53$. Normalize them to sum to one, and write $w$ for the normalized mass at $y=103$. The same proof gives strict positivity there. Changing the source from $X_t$ in rational units to $53X_t$ in numerator units adds a constant to its logarithm. The central Gaussian weights still give one half each before and after the cut, with every fixed number of boundary dates of vanishing mass.

On the pre-cut side, averaging over the possible cut dates at each fixed label of positive limiting mass gives probability $1/4$ of two ones, hence $1/8$ of the total. We use the average over the dates, without asserting the same probability at each date. We specify why the fixed-pattern input also works on this grid. The inverse-gap law in the proof of Proposition 8.1 has ternary root $y/53$. The terminal-block comparison in the proof of [parity, Lemma 4.1](parity/main.pdf) works at this root by taking arbitrarily large positive representatives modulo each finite power of three. The finite label restriction is then applied by absolute continuity as there. In the marked-anchor argument of [profiles, Section 2](profiles/main.pdf), the mark for two adjacent odd states asks for the adjacent gap to be one. Its independent mean is $1/2$, and anchors have density $1/2$. The argument uses only that block comparison, the gap clock law and irrational rotation. In particular its uniformity in phase permits the changed real offset on this grid. The two-bit pattern is unchanged by reversal. This supplies the stated pre-cut probability for each fixed label of positive mass. Other fixed labels contribute zero in the limit.

After the cut, at each fixed label consider the two-odd indicator $f(r)$ along its forward numerator orbit. The cut law uses averages of $f(r)F(s+ra)$ with a shift that can include the inverse offset. It suffices to bound prefix averages uniformly in $s$. Decreasing Gaussian weights transfer such bounds by summation by parts as in [parity, Section 5](parity/main.pdf), with total weight tending to $1/2$.

* For an eventually periodic path the weighted average tends to its cycle pair frequency, by equidistribution on each progression modulo the period. The cycle at 103 has 8 pairs in 29 positions. Any other cycle of retained numerators has minimum greater than 256, since every retained numerator up to 256 reaches this cycle. The product identity for a period then forces the odd fraction to be at least $a/\ln(3+53/256)>17/29$. A circular binary word of odd fraction $p$ has pair frequency at least $2p-1$. Thus these other cycles give at least $5/29>1/6$.
* Every positive integer orbit that is not eventually periodic tends to infinity, since a repetition would make it eventually periodic. If $J_N$ counts odd states in its first $N$ positions, the product of step ratios gives $\ln(T_{53}^N y/y)=-Na+bJ_N+o(N)$. Hence $\liminf J_N/N\ge a/b$. The number of adjacent odd pairs is at least $2J_N-N-1$. To bound the weighted average from below put $D=[2(b-a),b)$ and $z=F(2(b-a))$. Then $fF\ge zf+\mathbf1_D(F-z)$ pointwise. Rotation averages are uniform in the initial phase since the second function has bounded variation. Using $|D|=2a-b$ gives a lower limit at least

$$
\frac1b\int_{2(b-a)}^b F(v)\,dv=\frac16 .
$$

Exhausting the labels by finite sets, the total lower bound on pair probability is $1/8+(1/2)(1/6+w(8/29-1/6))$. This proves both formulations.

More precisely, let $W$ be the normalized mass of all retained labels reaching the cycle at 103, and $U$ the analogous mass reaching a different cycle. The same summation gives a lower bound on the pair probability of

$$
\frac5{24}+\frac{19W}{348}+\frac{U}{348}.
$$

Indeed the other cyclic lower bound improves the escaping-path bound by $5/29-1/6=1/174$ before multiplication by $1/2$. This strengthens the statement since $W\ge w$. It still uses the limiting inputs from the companion drafts.

[Exact counts at twelve dates](grid-data/README.md) compare the integer and noninteger grids, with the contributions from the two specified cycles tabulated separately.

## Finite part

This Python 3 check uses exact integers for the cycle, the product comparison and the endpoint convention. It does not verify the limiting inputs.

```python
from math import isqrt
from fractions import Fraction as F

def step(n, q):
    return (3*n+q)//2 if n%2 else n//2

x = 103
cycle = []
for _ in range(29):
    cycle.append(x)
    x = step(x, 53)
assert x == min(cycle) == 103 and len(set(cycle)) == 29
assert sum(n%2 for n in cycle) == 17
assert sum(n%4 == 3 for n in cycle) == 8
for n in range(1, 257):
    if n%53:
        for _ in range(68):
            n = step(n, 53)
        assert n in cycle
assert (3*256+53)**17 < 2**29*256**17
assert (F(8,29)-F(1,6))/2 == F(19,348)
assert 8*F(19,348) == F(38,87)
assert (F(5,29)-F(1,6))/2 == F(1,348)
for t in range(1, 500):
    size = lambda q: isqrt((q*q*4**t)//3**t)
    assert size(53)//53 == size(1)
for n in range(1, 4097):
    assert step(53*n, 53) == 53*step(n, 1)
    assert (n%4 == 3) == bool((n%2) and step(n, 53)%2)
print("Cycle, pair count, product, weights and grid identities checked.")
```
