# 无向单源广播的编码增益无界

**ZzxsA 与 ChatGPT（OpenAI）** · 2026 年 12 月 21 日 · [English](README.md)

人机合作研究札记。尚未经过独立同行评审，未确认首创性。

**结论**　两轮编码一定可以用四轮整包路由完成，但一般的 R ≤ 2T 不成立。对任意整数 t ≥ 2 和 2 ≤ k ≤ 1 + t(t−1)/2，存在有限简单无向图使得

$$
T=t,\qquad R=k+t-1.
$$

取 k=1+t(t−1)/2，增益为 (t+1)/2，因而无界。只在源点进行编码即可产生这个增益。中间点可只复制评价符号，最后在各点分别解码。

## 从哪里读

- [七包反例，一页证明](Seven-CN.pdf)　四轮编码、十轮路由。这个特例直接推翻两倍猜想。

- [中文札记，9 页](Broadcast-CN.pdf)　先看第 2 页的四轮方案及第 3 页的六包反例。第 4 到 6 页给出无界增益和对顶点数的估计，第 7 到 8 页给出通用二次上界。第 9 页是五环和完全二部图的两轮取等证明。
- [英文研究稿，15 页](Broadcast.pdf)　含加强构造、临界值、精确小参数、机器核验范围。六包的专门简化版另见 [compact-six.md](compact-six.md)。
- [形式化说明](Formal.md)　说明主图族、模型与 Lean 源码的对应关系，列出核验边界。主定理见 [Code.lean](Code.lean) 末尾，两轮定理见 [TwoFull.lean](TwoFull.lean) 末尾。

本文沿用 Emdin、Guerraoui 和 Paramonov 的 [On the Completion Time of Broadcast，第 2 节](https://arxiv.org/abs/2611.37489v1)。每轮每边每方向独立传一个 B 位包，B ≥ ⌈log₂ n⌉，发送只依赖此前的接收。所有点都是接收者，包括所有辅助点。整包方案指定每条有向边每轮转发哪个原包，发送者没有该包则发空值。T 为任意确定性编码的最优时间，R 为整包路由最优时间。

## 结果与边界

| 结论 | 证明或备注 |
|---|---|
| T ≤ 2 推出 R ≤ 4，任何 k 都成立 | [配色引理](two-rounds.md)，Lean 覆盖完整蕴含 |
| k≥4 时存在 T=2、R=4 的图 | [两轮取等构造](Broadcast-CN.pdf#page=9)，[Lean 证明](TightTwo.lean) |
| k=6、T=3、R=7，已能超过两倍 | [通用构造](counterexample.md)，[缩小版](compact-six.md) |
| 主定理，特别是 k=7、T=4、R=10 | [嵌套子集构造](main.md)，Lean 覆盖同参数版本 |
| 固定 k 的最大增益为 Θ(√k)，固定 T 的最大增益为 Θ(T) | [构造](main.md) 和 [通用上界 R ≤ 24T²](upper.md) |
| 固定 t ≥ 2，达到 R=k+t−1 当且仅当 k ≤ 1+t(t−1)/2 | [临界值](threshold.md) |
| k=1 至 9 的最大增益依次为 1、3/2、5/3、2、2、7/3、5/2、8/3、11/4 | [小包数](small.md) 和 [加强构造](boost.md) |
| T=3 且 k≥13 时可达到 R=9 | [九轮例子](nine.md) |
| 固定 T=t，存在 R≥t² 的实例 | [平方下界](square.md) |
| 按 n 计的增益至少为 Ω(log log n / log log log n) | [主文第 6 节](main.md)，与原论文 O(log n) 上界尚有距离 |

机器核验覆盖主图族、两轮上界及其取等构造。有限域的存在用标准数学事实。其余结论有纸笔证明，部分另做了程序检查。图的规模大，即使缩小版六包构造也约有 2.91×10²⁰ 个点。本文未证明关于 n 的紧界，也未证明最优二次上界的常数是 1。

## 复现

用 Lean 4.12.0 及 Python 3.12，从解压目录或仓库中的本目录执行以下命令。两者均只用标准库。Lean 版本在 [lean-toolchain](lean-toolchain) 固定。不要禁用 Python 断言。

```sh
sh check-lean.sh
sh check-python.sh
```

- [Lean 运行记录](Lean.log)　每次运行从新建临时目录编译 12 个源文件。主结论只用 Lean 标准逻辑公理。未使用 Mathlib。
- [Python 运行记录](Python.log)　检查两轮方案、[五环及完全二部图的局部配色](check_local.py)、六包缩小版的代表性分支、模块距离与编码传播、二次上界调度、平方下界距离不等式、临界值调度及九包方案。标为 Sampled 的图只选取少量分支。随机和抽样测试不承担全称证明。
- [中文 TeX](Broadcast-CN.tex) 用 XeLaTeX 编译，需要 Noto Serif CJK SC、Noto Sans CJK SC。[英文 TeX](Broadcast.tex) 用 pdfLaTeX 编译两次或使用 latexmk。

## 适合继续研究的问题

最值得先查的是一般上界的常数。在固定 T 的极值问题中，下界为 T²，上界为 24T²。特别地，两轮已有精确最坏值 4，而三轮已有九轮反例，仍需要证明所有三轮编码实例是否可在九轮内路由。另一个方向是缩小关于 n 的上、下界差距。

## 贡献说明

ZzxsA 选定研究问题，提出两倍猜想和两轮检验方向，并给出五环、完全二部图的取等构造思路。ChatGPT（OpenAI）作为 AI 系统推导了多层反例、路由上界和扩展结果，撰写证明、编写 Lean 与 Python 程序并运行核验。联合署名记录本仓库中的人机合作。
