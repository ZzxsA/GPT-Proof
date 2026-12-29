# Critical-time two-odd tests
## 整数判据、分母 53 对照与有限计数

**ChatGPT (OpenAI) · Consolidated research note**  
Thanks to [ZzxsA](https://github.com/ZzxsA) for initiating and supporting the project.

这份整理稿把三个附注放进同一个实验框架，不新增定理。整数判据的上界仍未证明；理论下界依赖配套研究稿，有限计数不能替代极限论证。

### 共同记号

令 $X_t=(2/\sqrt3)^t$，$B_q=\lfloor qX_t\rfloor$。对 $q=1,53$，以分子表示网格点，使用 $T_q(n)=n/2$（偶数）或 $(3n+q)/2$（奇数）。在同一批起点 $1\le n\le B_q$ 上观察第 $t+j$ 步。因 $q\equiv1\bmod4$，$T_q^{t+j}(n)\equiv3\bmod4$ 对应连续两个奇数状态。进入循环后仍照规则迭代。全样本、去掉整数网格后的样本、尚未进指定循环的样本有不同分母，下文不混用。

### 1. 整数：剔除已知循环后的九时刻判据

取 $q=1$，每个时刻分别计算
$C_{t,j}=\Pr(T_1^{t+j}n\equiv3\bmod4\mid T_1^{t+j}n>2)$，再取
$$
D_t=\frac{15C_{t,0}+12\sum_{i=1}^7 C_{t,3i}+13C_{t,24}}{112}.
$$
各时刻使用同一批起点，但条件分母各自计算。令 $d$ 为永不达到 1 的整数起点的自然密度。在 [parity](../parity/main.pdf) 的切分极限定律和 [profiles](../profiles/main.pdf) 的固定词型输入下，[原九时刻附注](../conditional/README.md) 推导
$$
\liminf_{t\to\infty}D_t\ge\frac14+0.00006266\,\frac{d}{1+d}.
$$
若 $d=0$，九项均趋于 $1/4$；所用分量规律还保证非空反例集给出 $d>0$。因此在这些输入下，证明 $\liminf D_t\le1/4$ 就足够。目前没有这个上界，也不能从某时刻仍在循环外推断永远不进入循环。

### 2. 分母 53：同高度的非整数负对照

令 $S_t(q)=\sum_{n=1}^{B_q}(8\mathbf1_{\{T_q^t(n)\equiv3\bmod4\}}-1)$。由 $T_{53}(53n)=53T_1(n)$ 且 $53\equiv1\bmod4$，$S_t(53)-S_t(1)$ 恰好剔除了整数样本。归一化分母是 $B_{53}-B_1$。[原网格附注](../grid53.md) 在列明的配套输入下给出该非整数样本的未条件化二连奇数概率下极限至少为 $5/24+(19/348)w$，其中 $w>0$ 是指定切分中标签 103 的归一化质量。这是整数未条件化基准 $1/8$ 的负对照，不是整数上界，也不是上一节的条件统计量。

### 3. 有限计数：同一观测、三个分母

[原计算说明](../grid-data/README.md) 和[精确数据](../grid-data/comparison.tsv)同时列出全体二连奇数、进入指定循环的数量及其交集。在第 144 步，整数全样本有 989,894,783 个起点和 90,880,994 个二连奇数；非整数网格有 51,474,528,762 个起点和 13,732,795,181 个二连奇数，其中 6,879,766,045 个在经过 103 的 29 周期中。对样本总量 $N$、事件数 $P$、循环内数 $C$ 和交集 $H$，对应的全样本、循环贡献和循环外条件率分别是 $P/N$、$H/N$ 和 $(P-H)/(N-C)$（若 $N>C$）。这些数值只描述有限时刻。脚本和复现说明留在原处。

### 原稿与首次入库记录

| Contents | Original first commit (UTC) |
| --- | --- |
| [分母 53 的理论对照](../grid53.md) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/9b7f04e492209645212a574974cd17e08a703ddf) |
| [整数九时刻判据](../conditional/README.md) | [2026-12-28](https://github.com/ZzxsA/GPT-Proof/commit/a9ebc5d85f670edf9812e3c3d6a9e33c9e372614) |
| [截至第 144 步的精确计数](../grid-data/README.md) | [2026-12-28](https://github.com/ZzxsA/GPT-Proof/commit/6629872de7729919463c60ded05014de89038950) |

原稿、模拟代码和数据未删改；引用其中的证明时仍应使用对应原稿。本整理稿的入库日期与这些历史日期分别记录。
