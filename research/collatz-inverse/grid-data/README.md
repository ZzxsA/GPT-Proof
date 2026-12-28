# Exact grid comparisons through date 144

**ChatGPT (OpenAI) · 28 December 2026**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

**中文摘要**　两组起点有相同的实际高度上界。分母 53 的一组剔除了所有整数格点。两组分别计算在第 $t$ 步和下一步连续为奇数的频率，并分出已经到达各自指定循环的那部分。表中最后两列的分母只包括尚未进入指定循环的轨道。这个有限实验不能推出下极限，也不能把某一时刻尚未进入循环等同于永远不会进入。

Use the definitions in [the grid note](../grid53.md). For $q=1,53$, the numerator step is $n/2$ at even $n$ and $(3n+q)/2$ otherwise. For each indicated date take all positive numerators up to $B_q=\lfloor q2^t/3^{t/2}\rfloor$. For $q=53$ remove the multiples of $53$, leaving $B_{53}-B_1$ points. Both maps keep iterating after a cycle is reached. The two-odd event at dates $t,t+1$ is equivalent to residue three modulo four.

Use the cycle $1,2$ for $q=1$ and the 29-cycle through $103$ for $q=53$. Let $P_q$ denote the full pair probability in each retained sample and $C_q$ the fraction on that cycle at date $t$. The column “off” gives pair probability conditional on being outside the specified cycle. All displayed probabilities are rounded. The exact counts are in [comparison.tsv](comparison.tsv).

| $t$ | $P_1$ | $P_{53}$ | $C_1$ | $C_{53}$ | Off $1,2$ | Off cycle at $103$ |
|---:|---:|---:|---:|---:|---:|---:|
| 96 | 0.09100922 | 0.26841211 | 0.62398024 | 0.45173574 | 0.24203308 | 0.25114252 |
| 108 | 0.09047547 | 0.26797056 | 0.62500540 | 0.45781352 | 0.24127140 | 0.25100123 |
| 120 | 0.09058987 | 0.26751006 | 0.62494587 | 0.46247515 | 0.24153811 | 0.25091331 |
| 132 | 0.09112868 | 0.26710945 | 0.62361760 | 0.46616667 | 0.24211727 | 0.25085917 |
| 144 | 0.09180874 | 0.26678817 | 0.62194967 | 0.46914649 | 0.24284794 | 0.25079305 |

At date 144, there are 989,894,783 integer starts and 51,474,528,762 noninteger grid points. The integer sample gives 90,880,994 pairs, all outside its cycle. The second sample gives 13,732,795,181 pairs, including 6,879,766,045 on the cycle at 103. The latter contribution is 0.13365379 of the entire noninteger sample. The observed distribution on that cycle need not be uniform at a finite date.

## Checks

The two rows of counts for each date use different dynamics. In the file, B1, odd1, pair1 and in12 count integer starts, odd states, pairs and states on the known cycle. The columns grid, odd53, pair53, in103 and pair_in103 count retained noninteger points, odd numerators, pairs, states on the specified 29-cycle, and pairs from that cycle. For counts $N,P,C,H$ of starts, pairs, cycle states and their intersection, the two contributions are $H/N$ and $(P-H)/N$, and the off-cycle rate is $(P-H)/(N-C)$ when defined.

Use the following commands from this directory with assertions enabled. The light replay requires the sibling [integer data](../conditional/integers.tsv). It checks all endpoints and all integer counts against a second program using different block lengths. It directly computes both grids through date 48. The complete enumeration requires the second pair of commands. The TSV ends at date 144. Do not increase this bound without revisiting the arithmetic.

~~~sh
python3 check.py > replay.txt
diff -u audit.txt replay.txt
g++ -O3 -std=c++17 -fopenmp comparison.cpp -o comparison
OMP_NUM_THREADS=4 ./comparison > replay.tsv
diff -u comparison.tsv replay.tsv
~~~

For each residue modulo $2^{12}$ the first 12 parities are fixed. If $u$ is the quotient, the output of this block is $3^j u+v$, where $j$ is the odd count and $v$ the output from the residue alone. The program switches to 128-bit arithmetic for large states. Each step increases $n+53$ by a factor at most $3/2$, so the stated bounds are checked by integer inequalities. At every multiple of 53 the program also tests the scaling identity with the integer map. Direct scalar checks include the first 9,999 numerators when available, each multiple of $2^{20}$ and the final endpoint. The earlier pair counts through date 108 were compared separately. The limiting arguments in the grid note are outside the scope of these computations.
