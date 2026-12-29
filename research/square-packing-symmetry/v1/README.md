# 镜像对称下的正方形装填：首项系数

Ziwei Hong · GPT (OpenAI), AI contributor

[12 页研究稿（PDF）](paper.pdf) · [Typst 源码](main.typ)

**状态：研究稿。** 本版记录上下界方案，不把镜轴下界或临界区首项列为已经独立核验的定理。

## 核查结果

- 条件与结论要分清。允许单位块转动和跨镜轴，排布整体必须在指定对称群下不变；稿中的全对称公式只沿 (n=0,1\pmod4) 的可行规模讨论，误差是加性的。在偶数 (k) 的 (k^2+1) 序列上，待证的关键区分是：四重旋转不增加首项，两条坐标中线的镜像使**相对面积下界的边长修正**从 (A) 增至 (2A)。这不等于精确的有限规模最优值，也不解决最优排布是否终将失去一切非平凡对称性。
- 上界的构造与块数修正比下界更容易独立核查。全对称方案在象限中复制矩形带，另外处理中心与轨道余数；其主系数由四份象限缩放得到。中线相位模半整数的局部论证和成本最小化与写出的常数相容，但还不足以推出全局下界。
- **复核入口：第 6、7、10 页。** [原库的路径相位](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/SquarePacking/WastedSpace/SharpWaste/Spans/PairPhase.lean)允许路径在内部截断，[回落估计](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/SquarePacking/WastedSpace/SharpWaste/Spans/PackingReturn.lean)也允许带支撑的门函数；这两点**不**自动给出新的半区整体估计。建议把“外边界到中线”的有限误差引理单列，明确同组样本如何同时满足两段条件，证明中线过渡带和两侧分摊不改变 (P_S/2)、(N_S/2) 的系数，再复核临界区的空隙预留能否与该局部化共用。现有 Lean 链接只指向所用前作，并非本稿新增结果的形式化证明。

## 与已有结果的区别

- [Karakuş 的固定版本](https://github.com/Hakkush-07/square-packing/blob/67b915fc4a47e7d2af7c763e2f30c10cb22c62d8/docs/adding-squares.md#one-formula-for-every-count)已有无对称约束的统一首项及常数 (A)。复制的密度一严格性在本稿中明确作为该公式的推论，不是独立首项突破，也不回答 [Daniel 的逐点复制问题](https://evand.github.io/square-packing/problems.html)。
- 最接近的公开提问是 Daniel 对最优装填失去对称性的讨论。未在所查资料中发现等价的镜像首项公式或按对称群分化的常数；若下界补齐，这才是本稿主要新增量。仅有四种方块朝向并不等于排布在四重旋转或全部镜像下不变。
