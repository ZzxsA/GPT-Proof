<!-- Generated from registry.json by tools/catalog.py build -->
# Fourier transforms and I/O · 计算复杂度

[Catalogue · 全部专题](../../CATALOG.md)　/　[Hexagon · 逐版归档](../../publications/README.md)

先读 Fourier 研究笔记，再看两条不同的约束。DFT 稿研究固定块宽下的缓存容量，局部读取稿讨论时间窗口。双块宽转置稿把同一条访存轨迹放在两种块宽下比较。

Dates link to the first recorded commit for each path (UTC). 日期链接到原路径首次入库的提交。研究状态仅用于整理。

| Work · 原文 | Scope · 内容与关联 | First Git · 首次入库 | Record · 记录 |
| --- | --- | --- | --- |
| [Fourier follow-ups and proof notes](../../research/fourier-followups/README.md) | 两条 Fourier 研究路线及其共同的通信下界。作为研究背景引用。<br>关联 [exchange](../../research/exchange/exchange.pdf) | [2026-12-26](https://github.com/ZzxsA/GPT-Proof/commit/2fd2b032ba7fc7e9588286c7836607ac575578c2) | 笔记 · 研究中<br>`fourier-notes` |
| [Cache Size and the I/O Complexity of Exact Fourier Transforms](../../research/dft-cache/dft-cache.pdf)<br>[Checks](../../research/dft-cache/README.md) | 精确循环 DFT 的外存传输次数、保留信息下界及宽矩阵转置。<br>关联 [exchange](../../research/exchange/exchange.pdf) · [fourier-notes](../../research/fourier-followups/README.md) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/e942610fcd43a74397184e6aa1f7a485b1c29709) | 稿件 · 后续研究<br>`dft-cache` |
| [Memory capacity and local read counts for exact Fourier transforms](../../research/fourier-capacity/fourier-capacity.pdf)<br>[Checks](../../research/fourier-capacity/README.md) | 通过 Fourier 子矩阵秩刻画重叠时间窗口中的读取次数与容量选择。<br>关联 [fourier-notes](../../research/fourier-followups/README.md) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/7953ad9494b81253aa358a7aaaeb104e0193ef7d) | 稿件 · 研究中<br>`fourier-capacity` |
| [Rank Stability of Fourier Submatrices and Information Limits of Memory-Limited Fourier Computation](../../research/fourier-submatrix-rank/v2/main.tex)<br>[PDF](../../research/fourier-submatrix-rank/v2/paper.pdf) · [Edition notes](../../research/fourier-submatrix-rank/v2/README.md) | 近迹秩下界的相对稳定性、子群覆盖、保秩扩张及精确线性 DFT 双窗口局部读取约束；整合前稿，不主张任意阶全局复杂度下界。<br>关联 [fourier-capacity](../../research/fourier-capacity/fourier-capacity.pdf) · [fourier-notes](../../research/fourier-followups/README.md) · [fourier-read-prefixes](../../research/fourier-read-prefixes/v1/main.tex) · [dft-cache](../../research/dft-cache/dft-cache.pdf) | [2026-12-29](https://github.com/ZzxsA/GPT-Proof/commit/3db4722e2aace16ce2f8585d95917f97949ffd30) | 稿件 · 研究中<br>`fourier-submatrix-rank` |
| [Identifying finite abelian groups from Fourier read prefixes](../../research/fourier-read-prefixes/v1/main.tex) | 在指定的精确 Fourier 读数模型中，通过读取前缀识别有限阿贝尔群，并研究自适应查询复杂度。<br>关联 [fourier-capacity](../../research/fourier-capacity/fourier-capacity.pdf) · [fourier-notes](../../research/fourier-followups/README.md) | [2026-12-29](https://github.com/ZzxsA/GPT-Proof/commit/3db4722e2aace16ce2f8585d95917f97949ffd30) | 稿件 · 研究中<br>`fourier-read-prefixes` |
| [A two-scale lower bound for coded transposition](https://github.com/ZzxsA/GPT-Proof/blob/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a/research/drafts/04-coded-transposition.pdf) | 固定标量轨迹下的双块宽联合下界。重点是允许域上线性混合后仍要付出的代价。<br>关联 [exchange](../../research/exchange/exchange.pdf) · [dft-cache](../../research/dft-cache/dft-cache.pdf) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a) | 稿件 · 后续研究<br>`two-scales` |
