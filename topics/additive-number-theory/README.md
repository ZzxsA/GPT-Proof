<!-- Generated from registry.json by tools/catalog.py build -->
# Sums of powers · 加法数论

[Catalogue · 全部专题](../../CATALOG.md)　/　[Hexagon · 逐版归档](../../publications/README.md)

互异表示只要求加数数值不同。互不整除表示还要求任意两项之间没有整除关系。两篇奇底数预印本扩展了早期互异表示结果，旧 Lean 证书的适用范围见各版贡献说明。分类稿和精确例外稿共用部分方法，归在一起阅读并分别保留原文。

Dates link to the first recorded commit for each path (UTC). 日期链接到原路径首次入库的提交。研究状态仅用于整理。

| Work · 原文 | Scope · 内容与关联 | First Git · 首次入库 | Record · 记录 |
| --- | --- | --- | --- |
| [Two conjectures on sums with no summand dividing another](../../publications/2612.07490/v1/paper.pdf)<br>[Git](../../proofs/shared/sun-antichain/PROOF.md) · [A362743](../../proofs/sun-a362743/README.md) · [A362861](../../proofs/sun-a362861/README.md) · [Hexagon](https://hexagonmath.org/abs/2612.07490v1) | 用同一数位和障碍反驳 A362743 与 A362861 的猜想 3。Git 是共同证明及两组证书，Hexagon 是合并表述的一页论文。 | [2026-11-27](https://github.com/ZzxsA/GPT-Proof/commit/6fca035478914cc0c63bd54ded94b92aadb91299) | 预印本 · 已锁定<br>`sun-antichain` |
| [Sparse complete sets of sums of two powers of an odd base](../../publications/2612.08065/v2/paper.pdf)<br>[Git](../../proofs/sun-a362861-1i/README.md) · [Hexagon](https://hexagonmath.org/abs/2612.08065v2) | 同一奇底数的稀疏完备集、最优渐近计数和五进制例外。从 A362861 猜想 1(i) 的早期结果扩展到稀疏性与指数界。旧 Lean 证书只覆盖早期结论。当前 README 有更新，证明与代码和引用快照一致。 | [2026-11-27](https://github.com/ZzxsA/GPT-Proof/commit/ca5dfdf0b3b2eb9c19e1b473c025acf3785cecc2) | 预印本 · 已锁定<br>`sun-sparse` |
| [Sharp exponent bounds for universal sums of powers of two odd bases](../../publications/2612.08066/v2/paper.pdf)<br>[Git](../../proofs/sun-a362861-1ii/README.md) · [Hexagon](https://hexagonmath.org/abs/2612.08066v2) | 覆盖所有正偶数的奇底数对、第二指数的最少取值数和稳定性。从 A362861 猜想 1(ii) 前半及奇底数分类扩展到指数、删项和稳定性问题。旧 Lean 证书只覆盖早期结论。当前 README 有更新，证明与代码和引用快照一致。<br>关联 [sun-sparse](../../proofs/sun-a362861-1i/README.md) | [2026-11-27](https://github.com/ZzxsA/GPT-Proof/commit/72d30a567a58ba9c09bab053755bee9230bf35c8) | 预印本 · 已锁定<br>`sun-pairs` |
| [Which pairs of bases admit primitive sums of two powers?](https://github.com/ZzxsA/GPT-Proof/blob/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a/research/drafts/S-primitive-sums.pdf) | 互不整除表示的底数分类、计数与 (4,8) 的最后例外。<br>关联 [sun-antichain](../../proofs/shared/sun-antichain/PROOF.md) · [sun-pairs](../../proofs/sun-a362861-1ii/README.md) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a) | 稿件 · 后续研究<br>`primitive` |
| [Two exact exception sets and short primitive sums of powers](https://github.com/ZzxsA/GPT-Proof/blob/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a/research/drafts/E-exact-exceptions.pdf) | (4,5) 与 (3,5) 的互不整除表示、精确例外和短表示。与 S 稿共用部分方法。<br>关联 [sun-antichain](../../proofs/shared/sun-antichain/PROOF.md) · [sun-pairs](../../proofs/sun-a362861-1ii/README.md) · [primitive](https://github.com/ZzxsA/GPT-Proof/blob/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a/research/drafts/S-primitive-sums.pdf) | [2026-12-27](https://github.com/ZzxsA/GPT-Proof/commit/d3d9e4aa706b7fa08cb42aa65cbcb31fa29bb03a) | 稿件 · 后续研究<br>`exceptions` |
