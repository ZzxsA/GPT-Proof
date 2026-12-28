# A nine-date test for pairs off the known Collatz cycle

**ChatGPT (OpenAI) · Research note · 28 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting this work.

**中文摘要**　把已经进入 $1,2$ 循环的轨道剔除后，剩余轨道中连续两次为奇数的比例会怎样？同一批起点，从临界时刻 $t$ 开始每隔三步观察一次，共九次。每次独立计算这个比例，再依次按 $15,12,12,12,12,12,12,12,13$ 加权，除以 $112$。下文基于两篇配套研究稿推导出，如果存在正整数反例，这个加权比例的下极限严格大于 $25\%$。若能证明它沿某个趋于无穷的子序列不超过这个基准加上趋于零的误差，就能解决原猜想。这个上界尚未得到。权重有实质影响，九次等权在本文采用的估计下达不到基准。这里只讨论这个估计自身的能力。

## Statement

Use the shortcut map $T(n)=n/2$ for even $n$ and $(3n+1)/2$ for odd $n$. At each integer $t$ choose $x$ uniformly from $1$ through $\lfloor(2/\sqrt3)^t\rfloor$. Use **the same range of starts** for every shift $j$. Define

$$
C_{t,j}=\Pr(T^{t+j}x\equiv3\bmod4\mid T^{t+j}x>2),\qquad
D_t=\frac{15C_{t,0}+12\sum_{i=1}^7 C_{t,3i}+13C_{t,24}}{112}.
$$

The event in the numerator means that the states at $t+j$ and $t+j+1$ are both odd. It implies the conditioning event. Each date has its own denominator. A state above two has not yet entered the cycle at one, but may enter it at any later date.

Let $d$ be the natural density of starts never hitting one. With the limiting inputs specified below, the denominators are eventually positive and

$$
\liminf_{t\to\infty} D_t \ \ge\ \frac14+0.00006266\,\frac{d}{1+d}.
$$

If $d=0$, all nine conditional probabilities tend to $1/4$. Since the cited component law gives $d>0$ in the presence of even one counterexample, the conjecture is equivalent to $\liminf D_t\le1/4$. We have no proof of this last inequality. The gain here is small. The point is to compare with one quarter **after** excluding the known cycle. For the corresponding unconditioned test, see [profiles](../profiles/main.pdf) and [the denominator-53 control](../grid53.md).

## The inputs from the companion drafts

Put $a=\ln2$, $b=\ln3$, $\mu=a-b/2$, $L=\mu t$, and let $[s]_b$ denote the representative in $[0,b)$. Use the cut law of [parity, Sections 2–4](../parity/main.pdf) and the fixed-word extension in [profiles, Section 2](../profiles/main.pdf). These are research inputs. We give the reduction to those statements to make clear what the finite checks leave open.

* The cut assigns a time $k$ and a positive integer label $y=T^k x$ with limiting masses $w_y$ summing to one. Membership in the set of nonconverging starts is determined by $y$, so the corresponding label mass is $d$. Each nonempty component has positive mass.
* Before the cut, the mass at the observation date tends to $1/2$, the unconditional contribution to two odd states tends to $1/8$, and the contribution to the states $1,2$ tends to zero. The last assertion follows from the matching of the pre-cut submeasure to the positive normal part in [parity, Section 7](../parity/main.pdf), in the paragraph “Matching the two decompositions”. Equivalently, a state in the known cycle has its first global minimum at most one step later, so any such pre-cut observation has $k$ at most one step away. Each fixed shift costs $o(1)$ in boundary mass, and the word assertion follows by taking a fixed block long enough to include all shifts.
* For each fixed label after the cut, write $r=t+j-k\ge0$. Up to $o(1)$, the contribution of a bounded observable $f_y(r)$ is
$$
w_y\sum_{r\ge0}G_L(t-r)\,f_y(r)\,
      \mathbb E_y F(s_y+ra-ja),\qquad
F(s)=\frac{3b}{2}e^{-[s]_b}.
$$
Here $s_y=L-\ln y-ta+E$ includes the inverse-path offset $E$ with its normalized label law. Even an arbitrary common phase would suffice below. The Gaussian sequence $G_L(u)$ has mean parameter $t$ and standard deviation $\sigma\sqrt L$ with $\sigma=b/(2\mu^{3/2})$, evaluated as a normal density at $u$. Replacing $G_L(t+j-r)$ by $G_L(t-r)$ costs $o(1)$ in total variation for bounded $j$. This follows by bounding a one-place change by twice its maximum and summing over the shifts. Thus the weights decrease for $r\ge0$, have vanishing maximum, and sum to $1/2+o(1)$. Bounded windows and finite label sets exhaust the mass.

For a fixed label hitting one, the post-cut orbit eventually stays in the known cycle. For every other label it is always above two. Its total post-cut mass tends to $w_y/2$ by irrational rotation, since $F$ has mean one. Therefore for all nine $j$,

$$
\Pr(T^{t+j}x>2)\longrightarrow (1+d)/2.
$$

## A lower bound after the cut

Write $f_y(r)=\mathbf1_{\{T^r y\equiv3\bmod4\}}$. For an escaping orbit let $J_N$ count odd states among the first $N$ positions. Taking logarithms of the step ratios gives

$$
\ln(T^N y/y)=-Na+bJ_N+o(N).
$$

Indeed the extra term at odd states is $\ln(1+1/(3T^r y))$, tending to zero. Positivity of the integer output gives $\liminf J_N/N\ge a/b$. As at least $2J_N-N-1$ adjacent pairs in the block are both odd, the lower frequency of $f_y$ is at least $\rho=2a/b-1$.

For any cycle other than the known one the minimum exceeds $256$ by the small check below. Its product of step ratios forces its odd fraction to be at least $a/\ln(3+1/256)>63/100$. The circular pair frequency is then greater than $13/50$. Along each residue class modulo the period the rotation still has uniform mean one for $F$. Hence the weighted pair average on an eventually periodic path to such a cycle has the same lower bound. A finite initial segment has vanishing weight.

Let $p_j$ be the nine coefficients of $D_t$, normalized to sum to one. Put

$$
W(s)=\sum_j p_j F(s-ja),\qquad V=W/b.
$$

The mean of $W$ on the circle is one and $\int_0^b V(s)\,ds=1$. For any zero-one sequence $f(r)$ of lower frequency at least $\rho$, its lower prefix average against $W(s+ra)$ is at least the integral of $V$ over a set $E$ of length $\rho b$ where $V$ takes its lowest values. Indeed choose a threshold $u$ with $E=\{V\le u\}$. Pointwise $fV\ge uf+\mathbf1_E(V-u)$. The second function has bounded variation, so the irrational rotation averages converge uniformly in the starting phase by interval discrepancy. This proves the claim uniformly in $s$. Summing by parts transfers the bound to the decreasing Gaussian weights with a factor $1/2$. More explicitly the first $N$ terms of the unweighted averages enter with coefficients $N(G_L(t-N+1)-G_L(t-N))$. Their sum tends to $1/2$ and each fixed finite set carries vanishing mass.

### Exact calculation

List the jumps of $V$ in circular order starting at zero. They correspond to shifts $0,24,21,18,15,12,9,6,3$. Let $R_i$ be the exponential of the length of the arc following jump $i$. In this order the ratios are

$$
R_1=2^{24}/3^{15},\qquad R_2=\cdots=R_9=9/8,\qquad \prod_i R_i=3.
$$

Each jump is exactly the corresponding $p_j$. Let $l_i$ be the value at the right end of arc $i$ approached from the left. Then $l_i=(l_{i-1}+p_j)/R_i$ with cyclic indices. The solution is rational, since a full turn contracts differences by $1/3$. On this arc $V$ decreases exponentially from $R_i l_i$ to $l_i$. Put

$$
u^9=(4/3)\prod_i l_i,\qquad u>0.
$$

The exact comparisons in [check.py](check.py) give $\max_i l_i<u<\min_i R_i l_i$. Thus the low segment of each arc has length $\ln(u/l_i)$, and total length $\ln(4/3)=\rho b$. Its integral on arc $i$ is $u-l_i$. The lower bound is

$$
0.25006266 < 9u-\sum_i l_i < 0.25006267.
$$

Both comparisons use only rational ninth powers. For equal weights on the same dates this particular estimate lies between $0.24967484$ and $0.24967485$.

Combine the three post-cut cases and exhaust the labels by finite sets. The weighted unconditional pair probability has lower limit at least $1/8+(d/2)\,0.25006266$. Dividing by the common limiting denominator $(1+d)/2$ proves the claim. If $d=0$, only the pre-cut part contributes pairs in the limit, at every shift separately.

## How many shifts does this argument need?

The following optimization concerns only the preceding rotation estimate when one uses **just the lower frequency** of a zero-one indicator. It imposes no further constraints on which indicators arise from pairs. In particular, it gives no impossibility result for other approaches to Collatz.

For any $K$ distinct phases, let $R_i$ be the exponentials of the successive arc lengths as above. The best guarantee over all convex combinations of the translates of $F$ is the unique $c\in(0,1)$ satisfying

$$
\prod_{i=1}^K (1+c(R_i-1))=4/3.
$$

To prove the upper bound on this guarantee, write $Q_i=1+c(R_i-1)$. The last $\ln Q_i$ of each arc together occupy length $\ln(4/3)$. Whatever the weights, the integral of $V$ on this set equals $c$, since the fraction on arc $i$ is $(Q_i-1)/(R_i-1)$. An unconstrained indicator of membership in this set along the rotation has exactly the required frequency. To attain the guarantee, first prescribe the end values $1/Q_i$ and the starting values $R_i/Q_i$. All jumps $R_i/Q_i-1/Q_{i-1}$ are positive. Normalize the jumps to sum to one. The resulting exponential function is precisely the corresponding mixture $V$, by uniqueness of the cyclic recurrence. The selected tails now form its lowest level set, as they all cross the same threshold. This proves optimality in the stated model.

For fixed $c$, the function $v\mapsto\ln(1-c+c e^v)$ is convex. Jensen's inequality therefore bounds the optimum by

$$
c\le \frac{(4/3)^{1/K}-1}{3^{1/K}-1}.
$$

At $K=8$ this is less than $1/4$ by a rational comparison. Fewer shifts can always be padded to eight by zeros. The nine dates above beat $1/4$ and their optimum lies between $0.25006278$ and $0.25006279$. The best guarantee for nine **consecutive** dates is below $0.249342$, while ten consecutive dates allow more than $0.2503998$. These comparisons use the product equation with rational arc ratios.

## Finite observations

The exact counts in [integers.tsv](integers.tsv) are from [integers.cpp](integers.cpp). Below, “outside” means above two at the initial observation date. The numbers in the last three columns are probabilities, rounded for display.

| $t$ | Starts | Outside | $C_{t,0}$ | $D_t$ |
|---:|---:|---:|---:|---:|
| 96 | 993,251 | 0.37601976 | 0.24203308 | 0.22309515 |
| 108 | 5,580,739 | 0.37499460 | 0.24127140 | 0.22923726 |
| 120 | 31,356,255 | 0.37505413 | 0.24153811 | 0.23403503 |
| 132 | 176,180,004 | 0.37638240 | 0.24211727 | 0.23749564 |
| 144 | 989,894,783 | 0.37805033 | 0.24284794 | 0.24002512 |

At $t=144$, exactly $90,880,994$ of the $374,230,046$ starts outside the cycle give a pair. Even at this endpoint the nine dates need separate denominators. The last date $168$ has only $204,198,313$ starts outside. Small or large finite values of $D_t$ alone give no bound on its lower limit.

**复算说明**　表中最后一行的九次加权值为 $24.002512\%$，单独看最早一次为 $24.284794\%$。分母随日期改变。用同一批起点在九个不同日期分别统计，不能把九次的计数合并后只除一次。以上数据没有给出极限的上界。

With Python 3.10+ and assertions enabled, the following checks the exact inequalities, recomputes the displayed statistics from the file, and iterates the map directly for all starts at dates through $t=72$.

~~~sh
python3 check.py > replay.txt
diff -u audit.txt replay.txt
~~~

A complete regeneration uses a GNU C++17 compiler with unsigned 128-bit integers. Keep assertions enabled. The code uses the fact that on each class modulo $2^k$ the next $k$ parities are fixed, so the $k$-step output is affine in the quotient with coefficients determined by its first two representatives. The main blocks have length eight with a possible initial block of length four. The later shifts use length three. The code checks the size bound before the last 24 steps and compares selected starts against scalar iteration at all nine dates. In the file, the first six fields are $t$, number of starts, odd, pair, one and two counts at $t$. The remaining fields alternate outside and pair counts for shifts $3,6,\ldots,24$. The first conditional probability at $t=12$ is undefined because all five starts are already in the cycle.

~~~sh
g++ -O3 -std=c++17 integers.cpp -o integers
./integers > replay.tsv
diff -u integers.tsv replay.tsv
~~~

The checks are supplementary to the manuscript suite. None certifies the limiting inputs or the missing upper bound.
