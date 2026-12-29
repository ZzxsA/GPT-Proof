#let ink = rgb("#182f43")
#let teal = rgb("#076f67")
#let plum = rgb("#6a419c")
#let muted = rgb("#496276")
#let N = ("Libertinus Serif", "Noto Serif CJK SC")
#let H = ("DejaVu Sans", "Noto Sans CJK SC")
#set document(title: "镜像对称下的正方形装填", author: ("Ziwei Hong", "GPT (OpenAI), AI contributor"))
#set page(paper: "a4", margin:(top: 22mm, bottom: 22mm, x: 20mm),
  header: [#set text(font:H,size:9pt,fill:teal, weight:"bold")
    离散几何　/　单位正方形装填 #h(1fr) 研究笔记 II　·　2026.12.29
    #v(2pt)#line(length:100%,stroke:0.5pt + teal)],
  footer: [#line(length:100%,stroke:0.4pt + rgb("#bccace"))#v(1pt)
    #set text(font:H,size:8.8pt,fill:muted)
    镜像对称下的正方形装填 #h(1fr) #context counter(page).display("1 / 1",both:true)])
#set text(font:N,lang:"zh",size:11.8pt,fill:ink)
#set par(justify:true, leading:0.86em,spacing:1.09em)
#show heading.where(level:1): it => block(above:0pt,below:13pt)[#v(4pt)#text(font:H,size:21pt,weight:"bold",fill:ink)[#it.body]]
#show heading.where(level:2): it => block(above:14pt,below:6pt)[#text(font:H,size:13pt,weight:"bold",fill:teal)[#it.body]]
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
#let sub(t) = block(above:0pt,below:12pt,sticky:true)[#text(font:H,weight:"bold",size:10pt,fill:plum)[#t]]
#let boxnote(t) = block(width: 100%,inset: (x:12pt,y:10pt), fill:rgb("#edf7f4"),radius:4pt,stroke:(left:2pt+teal))[#t]
#let aside(t) = block(width:100%,inset:(x:10pt,y:9pt),fill:rgb("#f5f1fa"),radius:3pt)[#text(size:10.1pt,fill:plum)[#t]]
#let cap(t) = align(center)[#text(font:H,size:9.1pt,fill:muted)[#t]]
#let sha = "67b915fc4a47e7d2af7c763e2f30c10cb22c62d8"
#let repo = "https://github.com/Hakkush-07/square-packing/blob/"+sha + "/"
#let ref(path,t) = link(repo + path)[#text(fill:teal)[#t]]
#let lean(path,t) = ref("SquarePacking/WastedSpace/"+path+".lean",t)
#let sp(path,t) = lean("SharpWaste/Spans/"+path,t)
#let ch(path,t) = lean("SharpWaste/Charging/"+path,t)
#let tr(path,t) = lean("Transition/"+path,t)
#let src(t)=block(above:10pt)[#set text(font:H, size:9pt,fill:muted)
#t]
#sub[01　结果与证据范围]
= 镜像对称下的正方形装填：首项系数
#block(below:3pt)[#text(size:10.5pt)[Ziwei Hong · GPT (OpenAI), AI contributor]]
#block(below:8pt)[#text(size:9.5pt,fill:plum)[研究稿 · 镜轴下界与临界区比较尚未完成独立核验]]

将 $n$ 个可任意旋转的单位正方形装进一个正方形。允许边界接触，要求内部两两不交。记最小边长为 $s(n)$。若排布在指定群 $G$ 下不变，最小边长记为 $s_G(n)$，代价为 $Delta_G(n)=s_G(n)-s(n)$。允许固定块，也允许其他对称性。

记 $H$ 为水平和竖直中线的两次反射生成的四元群，$D_4$ 为外框的全部八个对称变换。令
$ t=sqrt(n), quad d_n=ceil(t)-t, quad A=10/3 dot.op 3^("2/5")=5.172818579 dots.c $
#boxnote[*拟证结果（证明稿）。* 在第 2 页列出的 Karakuş 估计下，沿以下范围内的整数 $n -> infinity$，本稿提出以下证明
$ s_G(n) = t + 2 A d_n^("2/5") n^("−1/5") + o(n^("−1/5")), $
$ Delta_G(n) = A d_n^("2/5") n^("−1/5") + o(n^("−1/5")). $
*全对称 $D_4$* 覆盖全部可行规模 $n equiv 0,1 (mod 4)$。四分之一转使除中心外的块组成四元轨道，反向可从充分大的网格选对角线轨道实现。

*双中线 $H$* 覆盖除 $n=(2k)^2-1$ 外的全部规模。该序列的余数问题见第 8 页。]

== 结论读法
*固定小数部分。* 若 $sqrt(n)$ 的小数部分趋于 $r in (0,1)$，则 $n^("1/5") Delta_G(n) -> A (1-r)^("2/5")$。这一部分只需第 2–6 页、第 7 页第一节及第 8 页的换算。

*最坏情形。* 仅对 $G=D_4$，记 $M_G(N)$ 为 $N<=n<=2N$ 中可行规模的最大代价。则 $N^("1/5") M_G(N) -> A$。这个结论无需第 7 页临界区论证。完全平方数上代价恰为零。

*与旋转对照。* 只要求四分之一转时，对可行规模有 $Delta_(C_4)(n)=o(n^("−1/5"))$。第 9 页给出构造。单条坐标镜轴的分段公式见第 11 页。

#boxnote[*一个直观检验。* 取偶整数 $k$，将块数从 $k^2$ 增至 $k^2+1$ 并允许全部重排。将最小边长减去 $k$ 再乘 $k^("2/5")$，普通和四重旋转情形都趋于 $A$，单中线趋于 $2^("2/5") A$，双中线与全对称都趋于 $2 A$。]

== 证明的关键
普通问题的下界顺着近水平、近竖直的路径比较位置。我们证明两件事。第一，有向倾角经平滑、插值后，相关的长条区域在中线上仍回到零。第二，跨轴方块造成的半格偏移在模半整数下消失。这使中线可作一次额外的端点，并且两侧的成本可以相加。

#aside[这是对现有工作稿的数学扩展。先前笔记采用的粗阶估计不足以推出本页结果。本稿核对了相关原文和部分 Lean 源码，未重跑完整库，也未将新增论证形式化。最值得复核的是第 6、7、10 页的区段截短与临界区估计。全文误差是加性的，$d_n -> 0$ 时不保证等价。]

#pagebreak()
#sub[02　已有工具与记号]
= 需要从普通装填问题借用什么
设外框边长 $L=k+r$，$k in NN$，$0<=r<1$，具体装填浪费 $W=L^2-n$。有时写 $L=K-Delta$，其中 $K=ceil(L)$。以 $W_G(L)$ 记 $G$ 对称装填的最小浪费，不预先规定块数。定义
$ E=L^("3/5"), quad F(r)=10/3 (12 sqrt(2)(1-r))^("2/5")=2 A (1-r)^("2/5"). $

Hakan Karakuş 的工作稿及其配套 Lean 库给出无约束的两条结果 [K1–K3]。当 $r$ 趋于 $(0,1)$ 内的常数 $r_0$ 时，$W_min(L)/E -> F(r_0)$。对任意 $n -> infinity$，
$ s(n)=sqrt(n)+ A d_n^("2/5")n^("−1/5")+o(n^("−1/5")). $
下界要用到这些结论证明过程中的估计。以下列出确切的接口，页末链接指向固定版本。本文没有假设加上镜轴后原定理能直接套用。

== 角度变化的共同上界　[K2, §§2–5]
记 $X=L^("1/30")$，$U=X^2$，$d=X^(-12)$，$e=X^(-6)$，$R=X^24$，$mu=X^(-7)$。于是 $d L=E$，$d^2 R=1$，$e R=E$。只需考察 $W<=M E$，$M$ 为任意固定常数。每个方向选一族沿平滑方向场运动的长条区域，以下称长窗。每个入口区间长 $U$，同向长窗内部不交。另有在必要处重新起始的短窗。

正放指边平行于外框。令 $P_i$ 为第 $i$ 个长窗的有向角横截面加权平均的绝对值，经局部线性插值后的函数。扣掉该窗的非负容差 $f_i$ 得 $V_i=(P_i-f_i)_+$，框外远处为零。用 $"TV"$ 表示一元函数总变差。每方向 $j$ 的两项成本为
$ B_j = U/E sum_i "TV"(min(V_i,mu)), quad T_j= U/E sum_i "TV"((V_i-mu)_+). $
第三项 $N_j$ 是该方向短窗回落的非负测度总量除以 $E$，包含重新起始的端点项。共同估计为
$ B_v+B_h+T_v+T_h+N_v+N_h <= 2W/E+o(1). $
竖直取样用 $(B_v,T_h,N_v)$，水平取样用 $(B_h,T_v,N_h)$。两组共用这条不等式。

== 为什么一次选线能得到两个比较
拿竖线为例。在倾角为 $u$ 的局部平行排列中，沿近竖直的块边方向上升一个单位的高度，需要走 $sec u$，多走 $sec u-1$，小角时约为 $u^2/2$。[K2] 先用两端的相位条件把累计多走的长度限制到接近某个整数减 $r$ 的值，再估算运动路径换成直线的误差。在固定小数部分下，绝大多数竖线的角平方积分因此至少约为 $2(1-r)$。再从同一竖线向左右两边追踪，检验这份倾角怎样回到端点条件。

== 误差的含义
原文先给定最终容差，再选取角度范围、平移比例、接触修剪量等参数，最后让 $L$ 足够大。下文的 $o(1)$ 包括按此次序可任意减小的量。只有有限个半区和区段，逐项缩小容差即可。原文总定理为排除反例而令 $W/E<= F(r)$，其构窗和比较估计本身允许任意固定 $M>=1$。
#src[源码　#ch("Tube","窗与剖面")　#ch("Totals","六项成本")　#ch("Stage","共同估计")　#sp("ComparisonPairs","固定 M 的选线输入")　#lean("Row","普通边长公式")]

#pagebreak()
#sub[03　构造上界]
= 让每个象限只有一个对角镜轴
== 一条矩形带的成本
以下将 $delta$ 用作矩形带在短边方向相对整数的缩短量。采用 [K1, §§2,6,7] 的端部引理与堆叠法。长度为 $l$、短边为 $h=j-delta$，取正整数 $m$，$z=1/m$，$D=sqrt(1+z^2)$，并取
$ j=ceil(delta+(delta+z)/(D-1)), quad u=(j+z)/D. $
于是 $0<=h-u<=z^2$，$h=2delta z^(-2)+O(z^(-1))$。每个倾斜堆叠有 $j$ 块，横向占距 $D$，损耗 $u D-j=z$。两端各有一个宽度随高度线性变化的梯形，单端损耗至多 $(2+o(1))sqrt(2z)u+O(m)$。取 $z$ 最接近 $(12sqrt(2)delta/l)^("2/5")$ 的倒整数。若 $delta$ 有正下界，整带损耗至多
$ l z+8sqrt(2)delta z^("−3/2")+o(l^("3/5")) = A delta^("2/5") l^("3/5")+o(l^("3/5")). $
此处 $l$ 可以换成相差 $O(l^("4/5"))$ 的参考长度选斜率，首项不变。若 $delta->0$，按 [K1, §7] 再限制 $m<=sqrt(l/32)$（向下取整，常数可收紧），损耗为 $o(l^("3/5"))$，且短边仍为 $O(l^("4/5"))$。整数边长时可直接用网格。

== 象限与中心十字
取 $kappa=K mod 2$，$y=(L-kappa)/2$。若 $kappa=1$ 留宽 1 的十字，中心及四臂放正放块，端点总损失小于 4。每个象限边长 $y=(K-kappa)/2-Delta/2$。在一角铺边长 $g=y-h$ 的整数网格，按 $delta=Delta/2$ 选 $h$。在网格两侧铺一条 $g times h$ 带及其对角镜像。

余下 $h times h$ 角落递归采用同一对角构造。所需粗界由 $D_0(y)<=C y^("3/5")+D_0(O(y^("4/5")))$ 归纳得到 $D_0(y)=O(y^("3/5"))$，故此角只花 $O(L^("12/25"))=o(E)$。把网格角朝向框心，沿中线反射四份，得
#boxnote[$ W_(D_4)(L) <= 4 dot.op 2 A (Delta/2)^("2/5") (L/2)^("3/5")+o(E)
= 4 A Delta^("2/5") E +o(E). $]

#grid(columns:(117pt,117pt,1fr),gutter:12pt,align:horizon,
 [#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(5 5)\"><rect x=\"0\" y=\"0\" width=\"103\" height=\"103\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M17.166666666666668 0 L17.166666666666668 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L103 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L103 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M51.5 0 L51.5 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 51.5 L103 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M68.66666666666667 0 L68.66666666666667 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 68.66666666666667 L103 68.66666666666667\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M85.83333333333333 0 L85.83333333333333 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 85.83333333333333 L103 85.83333333333333\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"103\" width=\"103\" height=\"37\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M9.3 103 L12.3 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 103 L22.6 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 103 L32.9 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 103 L43.2 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M50.5 103 L53.5 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M60.8 103 L63.8 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M71.1 103 L74.1 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M81.4 103 L84.4 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M91.7 103 L94.7 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"103\" width=\"103\" height=\"37\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M9.3 103 L12.3 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 103 L22.6 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 103 L32.9 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 103 L43.2 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M50.5 103 L53.5 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M60.8 103 L63.8 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M71.1 103 L74.1 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M81.4 103 L84.4 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M91.7 103 L94.7 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"103\" y=\"103\" width=\"37\" height=\"37\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L140 140\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g></svg>"),format:"svg",width:100%)],[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(75 75)\"><g transform=\"scale(1,1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(1,-1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(-1,1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(-1,-1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><path d=\"M-70 0 L70 0\" stroke=\"#18374b\" stroke-width=\"1.7\" /><path d=\"M0 -70 L0 70\" stroke=\"#18374b\" stroke-width=\"1.7\" /></g></svg>"),format:"svg",width:100%)],[#set text(size:10.1pt,fill:muted)
 *构造分区示意*　左图是一个象限，右图是四份镜像拼合。灰蓝为整数网格，绿色为两条倾斜带，紫色小角递归处理。虚线表示对角镜轴。为便于观察省去奇数边长时的中心十字。])

若指定数量，清空框心一个固定大小、边长与 $K$ 同奇偶的网格区域。对 $D_4$ 依余数补 0 或 1 块，对 $H$ 则沿水平轴居中放 0 到 3 块。还应删除的块数为 4 的倍数，可从整数核心的对角线取四元轨道，数目为 $Theta(L)$。换算时预留常数余量即可。
#src[来源　#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] 端部损耗及原始两带构造")　#lean("FourAngles/Envelope","统一估计")]
#pagebreak()
#sub[04　新增引理一]
= 插值后的长窗在镜轴上仍归零
令 $m=L/2$。本页取沿窗方向为 $b$，横向为 $a$，假设排布关于 $b=m$ 反射不变。要证在后面实际用到的长窗上，$P_i(m)=0$。证明不能只看原始角度，因为 [K2] 为避免接触的重复计数，在部分区间内改写了剖面。

== 平滑前后
用 $theta$ 表示模 $pi/2$ 选出的有向角，用 $beta$ 表示截断阈值。[K2] 在小角支 $abs(theta)<=pi/8$ 用向量 $(max(-beta,min(theta,beta)),0)$，在另一支用
$ (beta sin(4theta), -beta cos(4theta)). $
反射使第一分量变号，第二分量保持，包括 $45 degree$ 的歧义点。空隙和正放块的向量均为零，故框外的正放补全不影响此性质。

取 [K2] 的四分之一转不变平滑核 $K_0$，再与它关于一条坐标轴的反射取平均。所得核仍光滑、非负、积分为一，支撑半径不超过 $1/200$，保留转动不变性与所需的固定导数界。这一步在原核定义处作替换，保留 #lean("SharpWaste/TurnKernel","TurnKernel") 输出的全部核性质。卷积后第一分量在整条轴上为零，模长 $g$ 满足 $g(a,b)=g(a,L-b)$。因此无论长窗的壁是否对称，其在 $m$ 的有向平均都为零。

*扇区估计。* 一条保留路径在中线上不可能碰到 $45 degree$ 的方块。在该块内任一点，沿两个局部坐标各选距边较远的一侧，可在块内放进以此点为顶点、半径 $1/200$ 的四分之一圆盘。平滑核的四分之一转对称性保证这个扇区承载 $1/4$ 的质量。向量的第二分量处处非负，在该块恰等于 $beta$。故此点 $g>=beta/4$，与路径上 $g=O(e)$ 及 $beta>=X^(-2)$ 矛盾。

== 插值区间不可能覆盖中线
若发生插值，则存在中心 $c$ 满足 $abs(c-m)<=1/8$。按 [K2] 的错排接触条件，有两块 $i,j$，中心为 $(a_i,b_i),(a_j,b_j)$，满足
$ c=(b_i+b_j)/2, quad rho<=a_j-a_i<=1-rho, quad 3/4<=abs(b_i-b_j)<=5/4. $
其中 $0<rho<=1/10$。从 $i$ 出发向右和从 $j$ 向左的延续序列都至少走一步，因为终点要到达另一块或更远。两方向的倾角总和分别至多 $rho/2$，故两块各自倾角都不超过 $rho/2$。

把 $i$ 关于 $b=m$ 反射得到 $i'$。它与 $j$ 横坐标不同，横差至多 $1-rho$，纵差仅为 $2 abs(c-m)<=1/4$。两块各含同心正放方块，边长至少 $1/(cos theta+abs(sin theta))>=1-rho/2$。两个内方块内部相交，矛盾。故没有插值抹去中线的零点。

#aside[边界处理。取 $J=X^21$。选线时去掉靠横边 $2J$ 内的入口，只损失 $o(L)$。配对高度距横边至少 $J$，平移至多 $X^12$，整条路径与入口的偏差至多 $J/4$。加上窗宽 $U$ 和两壁偏移，所用窗在中线附近仍处于框内，故上述两块来自真实排布。]
#src[源码　#lean("SharpWaste/TurnKernel","平滑核")　#lean("SharpWaste/SignedCap","有向截断")　#lean("SharpWaste/VectorCap","向量")　#ch("Slabs","插值区间")　#ch("Persistence","错排与延续")　#ch("Run","角度和")　#sp("RetainPaths","路径偏移")]

#pagebreak()
#sub[05　新增引理二]
= 用变差较小的一半控制整条直线
以下取竖直线，横坐标记为 $x$，沿线高度记为 $b$。交换坐标即得另一方向。横坐标区间分成左、右两半，任选一半 $I$。把入口区间整个落在 $I$ 的长窗的低变差成本记为 $B_I$。去掉跨中央分界的一个入口区间只损失至多 $U$ 的候选宽度。

== 一条直线的上限
设 $v_i^-,v_i^+$ 是 $min(V_i,mu)$ 在纵向坐标 $b=m$ 两侧的总变差，计入外端。取
$ c_i = f_i+ 1/2 min(v_i^-,v_i^+) <= f_i+ 1/4 (v_i^-+v_i^+). $
由第 4 页，每半的剖面起止都为零。因此若 $c_i<mu$，在变差较小的那一半上，$P_i<=c_i$。这是因为截断后的峰值严格小于截断值，所以可以撤去上截断。对每个入口标签 $x$，在直线而非运动轨线上使用 $g$ 的偶对称，有
$ integral_(-2)^(L+2) (g(x,b)-c_i)_+ dif b
<= 2 integral_(-2)^(L+2) abs(g(x,b)-P_i(b)) dif b. $
不要求反射把一个长窗映成另一个被选长窗，也不要求各窗选取同一半。

== 选出同时适合两次比较的线
[K2] 的直线近似给出上式右边对所有入口积分的总和为 $O((U+1)W+W^2)=O(X^36)$。另有 $sum_i U f_i<=C xi W$，其中 $xi$ 可预先任意取小。设允许取样的线占全框宽的比例为 $p$。固定小数部分时取 $p=1$，第 7 页只允许角能量足够的线，并只在含合格入口的窗上计 $B_I$。反射使每半都有 $p L/2$ 的候选宽度，允许另去掉任意小比例。

若 $p$ 有正下界且 $a>B_I/(2p)$ 留有固定余量，取稍小的 $a'$ 仍满足此式。因 $sum_(i in I) U c_i<= B_I E/4+C xi W$，上限超过 $a'd$ 的标签宽度至多
$ (B_I/(4a')+C xi M/a') L < p L/2. $
而积分超额大于 $tau X^12$ 的其余标签仅有 $O(X^24/tau)=o(L)$。取 $xi$ 足够小，仍留正比例。故可同时满足 [K2] 的能量、平移、端点和坏高度排除条件。那里先把这些条件的总例外宽度压到小于所留余量，再以足够小的 $tau$ 把 $a'$ 放宽到 $a$。

#boxnote[设 $z$ 为保留高度上的有向倾角绝对值除以 $d$，$M_1=integral z dif b/R$。两次比较共用这些高度。由 $d^2 R=1$ 及 $0<=z<=a$，
$ Q <= integral z^2 dif b/R+o(1)<=a M_1+o(1). $
固定小数部分 $r -> r_0 in (0,1)$ 时 $Q=2(1-r_0)$，临界区的合格线取 $Q=2$。]
#src[源码　#sp("TwoApproximations","直线误差")　#sp("LowCells","低变差")　#sp("GoodLabel","选标签")　#sp("SampleLines","取样")　#sp("ComparisonPairs","配对")　#tr("FullCost","合格入口")]

#pagebreak()
#sub[06　新增引理三]
= 中线可以作第二个远端
每半取第 5 页的一条竖线。从选线沿近水平流向两边作比较。一边到框外，另一边到中线。两半合计四个区段，内部两两不交。下述 $S$ 表示其中任一区段。起始高度可按 [K2] 的符号规则向上或向下平移 $h=lambda/d$，$lambda>0$ 固定且足够小。

#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 440 54\" width=\"440\" height=\"54\"><rect x=\"2\" y=\"3\" width=\"436\" height=\"48\" fill=\"#f4f8f9\" stroke=\"#18374b\" stroke-width=\"0.8\"/><path d=\"M101 3 L101 51\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"3 2\"/><path d=\"M101 18 c -33.949999999999996 -9 -58.199999999999996 8 -97 -2\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"4,16 10,13 10,19\" fill=\"#087d72\"/><path d=\"M101 18 c 40.949999999999996 -9 70.2 8 117 3\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"218,21 212,18 212,24\" fill=\"#087d72\"/><circle cx=\"101\" cy=\"18\" r=\"2.6\" fill=\"#087d72\"/><path d=\"M101 36 c -33.949999999999996 -9 -58.199999999999996 8 -97 -2\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"4,34 10,31 10,37\" fill=\"#7549a1\"/><path d=\"M101 36 c 40.949999999999996 -9 70.2 8 117 3\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"218,39 212,36 212,42\" fill=\"#7549a1\"/><circle cx=\"101\" cy=\"36\" r=\"2.6\" fill=\"#7549a1\"/><path d=\"M326 3 L326 51\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"3 2\"/><path d=\"M326 18 c -36.4 -9 -62.4 8 -104 -2\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"222,16 228,13 228,19\" fill=\"#087d72\"/><path d=\"M326 18 c 38.5 -9 66.0 8 110 3\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"436,21 430,18 430,24\" fill=\"#087d72\"/><circle cx=\"326\" cy=\"18\" r=\"2.6\" fill=\"#087d72\"/><path d=\"M326 36 c -36.4 -9 -62.4 8 -104 -2\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"222,34 228,31 228,37\" fill=\"#7549a1\"/><path d=\"M326 36 c 38.5 -9 66.0 8 110 3\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"436,39 430,36 430,42\" fill=\"#7549a1\"/><circle cx=\"326\" cy=\"36\" r=\"2.6\" fill=\"#7549a1\"/><path d=\"M220 1 L220 53\" stroke=\"#18374b\" stroke-width=\"1.8\" /></svg>"),format:"svg",width:100%)
#cap[两条紫色虚线为所选竖线。各区段内两条轨迹构成一对，箭头指向该区段的远端。]

== 中线的相位只有两种
令 $chi(u)=exp(2 pi "i" u)$。沿行进坐标 $b$ 的原始相位为 $chi(b-sum_i F_i)$，其中 $F_i$ 只在第 $i$ 块内部非零，等于沿块的对应方向的局部中心坐标加 $1/2$。在 $b=m$ 若点不在任何开块内，相位为 $chi(m)$。否则该块与镜像共享内点，必为同一块。它只能正放或倾斜 $45 degree$。保留路径都在长窗网格中，第 4 页的扇区估计排除了后一种角度。正放块中心在轴上，故相位为 $-chi(m)$。

原文的路径相位式对任意终点成立。设 $g_1,g_2$ 为两轨道上的模长，按 [K2] 选择平移符号并把积分按正长度计。置 $D_S=integral_S (sec g_2-sec g_1)$，$q=lambda z$。在原相位比较中把两远端的相位差保留为 $0$ 或 $1/2$，由同一圆弦估计得
$ "dist"(D_S-q, 1/2 ZZ)<=epsilon. $
此处 $epsilon$ 是原路径误差与起点比较误差的和。若 $q<=C=lambda a<=1/8$，则
$ q <= integral_S (sec g_2-sec g_1)_+ + epsilon +4 C abs(D_S). $
事实上 $abs(D_S)>1/4$ 时末项已足够。否则 $D_S-q in [-3/8,1/4]$，若最近的半整数是 $-1/2$，则 $epsilon>=1/8>=q$，其余可取零。保留路径角度上限 $H_0=O(e)$，故 $abs(D_S)<=2H_0 integral_S abs(g_2-g_1)$。原文全体配对的差积分为 $O(h W)$，除以 $lambda R$ 后末项只花 $O(lambda)$，因为 $h e E=lambda R$。

== 相加时不重复使用浪费
以 $P_S$ 记水平高剖面在闭区段的变差成本，以 $N_S$ 记竖向回落测度在相应开区段的成本。起点由 [K2] 的端点排除使高剖面为零，另一端由第 4 页或框外零值得到。因此第二条路径所在长窗的高峰（以 $e$ 为单位）$b_p$ 的积分至多 $P_S/2+o(1)$，积分测度为 $dif b/R$。

对 $D=2sqrt(2a)$，乘权 $(1-b_p/D)_+$。舍去的矩至多 $a P_S/(2D)+o(1)$。剩余正跳的主系数至多 $b_p (1-b_p/D)_+/2<=D/8$，正跳总量至多 $N_S/2+o(1)$。于是
$ M_1 <= a/(2D) P_S+D/16 N_S+o(1)=sqrt(2a)/8 (P_S+N_S)+o(1). $
峰值变差在相邻闭区段上可加，回落测度在不交开区段上可加。每半两个区段合起来有 $2Q <= a sqrt(2a)/8 (T_(h,I)+N_(v,I))+o(1)$。
#src[源码　#lean("SharpWaste/AxialPhase","相位定义")　#sp("PairPhase","任意终点")　#sp("GridSource","沿轨道积分")　#sp("EndCap","起点")　#sp("PackingReturn","回落")　#sp("Accounts","区段可加性")　误差核查见第 10 页。]

#pagebreak()
#sub[07　下界合成与临界区]
= 为什么多放一块也要付出全额代价
== 每半的最优值
令 $delta=Q/2$，$w=W/E$。以下在成本和候选比例收敛的子列上写极限不等式。固定一半和一个方向，若 $p>0$，由第 5、6 页，对每个 $a>B_I/(2p)$ 有
$ T_(h,I)+N_(v,I) >= (16 sqrt(2) delta)/a^("3/2"). $
有限性排除 $B_I=0$。令 $a$ 递降到 $B_I/(2p)$，再对这个阈值作最小化，得到
$ B_I+T_(h,I)+N_(v,I) >= min_(a>0) (2p a+(16sqrt(2)delta)/a^("3/2")) =2 A delta^("2/5") p^("3/5"). $
最小值在 $a=(12sqrt(2)delta/p)^("2/5")$ 取得。$p=0$ 时右端取零即可。固定小数部分下，$p=1$，$delta=1-r_0$。两半、两个方向相加并用第 2 页共同上界，有
#boxnote[$ liminf w>=4 A (1-r_0)^("2/5")=2 F(r_0). $]
对 $r->r_0$，可先取 $r_0<b<min(2r_0,1)$。最终 $b/2<=r<=b$，用 [K2] 的能量下界 $2(1-b)$，再令 $b$ 递降到 $r_0$。这一步给出固定小数部分的结论。

== 刚超过整数时，哪些线可以取样
以下仅考察 $r->0^+$ 且 $n>k^2$。取 $c=r k^("2/5")$。称直线上实际倾角平方的积分至少为 1 时该线合格，空隙的倾角记零。两方向合格比例记 $p_h,p_v$。这里只在合格线上采用 [K3] 的 $Q=2$ 能量估计。若 $c->infinity$ 且 $w$ 有界，[K3, §4] 得两比例都趋于 1，直接得到 $liminf w>=4A$。

若 $c$ 有界，按 [K3, §2] 在横或纵坐标小数部分小于 $r$ 的周期条纹中预留一部分空隙，其面积除以 $E$ 为 $sigma$。令 $Y$ 为条纹并集以外的空隙面积。原文在取样前已经给出
$ sigma >= c(2-p_h-p_v)-o(1), quad Y/E<=w-sigma, $
$ sum_(j in {h,v}) (B_j+T_j+N_j)<=2(w-sigma)+o(1). $
其中只对含合格且未排除入口的长窗计低变差。高变差及短窗沿用 [K3] 的修剪规则。预留集合可不对称。只需合格线在两半等量，并把额外排除量压得足够小。故前述最小化给出
$ w-sigma>= 2 A (p_h^("3/5")+p_v^("3/5"))-o(1). $

又 $w<=2c+o(1)$。若 $c$ 的极限小于 $2A$，由 $p^("3/5")>=p$ 得 $p_h+p_v->0$，于是 $Y/E->0$。但 $k r^3->0$，且 $n>k^2$，故 [K3, §3] 给出 $r^("3/2")Y>=eta>0$，矛盾。其余子列上 $liminf c>=2A$，两项相加即有 $liminf w>=4A$。
#src[源码　#tr("ClearedSlits","预留")　#tr("ReducedVariation","变差")　#tr("ContactBudget","合并")　#tr("AngularBoard","选窗")　#tr("FullFraction","合格线占满")　#lean("TiltScales/OffSlit","条纹外空隙")]

#pagebreak()
#sub[08　从浪费换算到边长]
= 规定数量，逐个处理轨道余数
取 $t=sqrt(n)$，$K=ceil(t)$，$d_n=K-t$。对任意固定 $epsilon>0$，尝试
$ L=min(K, t+(2 A d_n^("2/5")+epsilon)t^("−2/5")). $
若 $L<K$，第 3 页的构造使用 $Delta=K-L<=d_n$，而 $L^2-n=(4 A d_n^("2/5")+2epsilon+o(1))L^("3/5")$。至少有 $epsilon L^("3/5")$ 块余量，足以修正中心的余数。要再删的块数为 $O(L^("3/5"))$，整数网格中的四元轨道足够。

== 若试探边长恰为整数
只需从 $K times K$ 网格删去 $q=K^2-n=O(K^("3/5"))$ 块。余数修正后每次从对角线上删一个四元轨道，直到达到目标。以下操作均对充分大的 $K$ 成立。

*全对称。* $K$ 为奇数时，按需删去中心块或保留。$K$ 为偶数时，$q$ 模 4 等于 0 或 3。后者把中央 $2 times 2$ 换成一个居中方块即可。

*双中线。* 奇数边长可再按需删去一对轴上块。偶数边长时，$q$ 模 4 等于 2，可在中央 $2 times 2$ 中放一对居中块。若 $q$ 模 4 等于 1 且 $q>=5$，在中央 $4 times 4$ 改放 11 块。以框心为原点，取中心及 $(0,plus.minus 1)$ 三块，再取 $(1,1/2)$ 和 $(1,3/2)$ 的两个四元轨道。此法未覆盖 $K$ 为偶数且 $q=1$ 的情形。对此例在 $K+(2A+epsilon)K^("−2/5")$ 用第 3 页的构造，仍有 $O(n^("−1/5"))$ 上界。

== 下界与区间最大值
当 $d_n->0$，面积下界足够。在公式适用的其余子列上令 $d_n->delta in (0,1]$。由上界，最优边长 $L_*=s_G(n)$ 最终在 $(K-1,K)$ 内，$n>(K-1)^2$。第 7 页给出
$ (L_*^2-n)/L_*^("3/5")>=4 A delta^("2/5")-o(1). $
除以 $L_*+t$ 即得所需边长下界。对 $D_4$，取 $k=ceil(sqrt(N))$，在 $(k+r)^2$ 附近选模 4 为 0 的整数 $n$。则 $n/N->1$。先对固定 $r in (0,1)$ 取极限，再令 $r$ 递减到零，配合第 2 页普通边长公式和上述构造，即得区间最大值的常数 $A$。

== 只加一条竖直镜轴
固定 $r$ 时，竖线分左右两半，每半只靠外端归零取上限，阈值变为 $a=B_I$。水平线沿长度两端及中线归零，不分横向两半，阈值为 $a=B_h/4$。第 7 页的最小化分别给两方向 $2^("2/5") F(r)$ 与 $2^("3/5") F(r)$。上界留宽 $kappa=K mod 2$ 的中缝并铺正放块，镜像两个 $L times (L-kappa)/2$ 矩形。每半从整数网格起，一条带跨整个高度，另一条带跨网格宽度，缩短量分别为 $Delta/2,Delta$。两带恰好填完余区，各自按长边优化即可。中心调整奇偶后，删二元轨道。故边长修正项是普通情形的 $(2^("2/5")+2^("3/5"))/2$ 倍。

#pagebreak()
#sub[09　对照构造]
= 只要求四重旋转就能省下四个端部
令 $C_4$ 由绕框心转 $90 degree$ 生成。以下构造证明，在 $n equiv 0,1 (mod 4)$ 上，
#boxnote[$ s_(C_4)(n)=sqrt(n)+A d_n^("2/5")n^("−1/5")+o(n^("−1/5")). $]
若 $d_n->0$，直接用全对称上界。否则只须在 $L=K-Delta$ 且 $Delta$ 有正下界时构造。取第 3 页的 $delta=Delta$，参考长度 $l=L$。把每堆块数 $j$ 调到与 $K$ 同奇偶，即至多加一，再按新值更新 $h,u$。此时 $B=K-j$ 为偶数，$0<=h-u<=2z^2$，先用边长 $L'=B+u$ 的框，只损失 $O(L z^2)$。

== 四臂共用一块倾斜的中心网格
以框心为原点，坐标记为 $(x,y)$。将四个边长 $B/2$ 的整数网格放在四角，留下两条宽 $u$ 的带组成的十字。取 $M$ 为至少 $u+10u z+10$ 且与 $n$ 同奇偶的最小整数。中心放一个倾斜的 $M times M$ 整数网格，其边界由
$ abs(x-z y)<=M D/2, quad abs(y+z x)<=M D/2 $
给出。两法向量垂直且模长为 $D$，因此确有四重旋转对称。该网格包含中央 $u times u$ 方形。对于 $abs(y)<=u/2$，$u/2<=x<=M D/2+z y$，第二式自动满足，因为 $u/2+z(M D/2+z u/2)<=M D/2$。右臂剩余区域因此只有一条斜界。

将与中心网格内部相交的角网格块删去。只需估算删后仍在中心网格外的空隙。每个产生这种空隙的块都接触中心网格边界。边界落在四角网格中的总长度为 $O(u z+1)$，这是因为其坐标绝对值至多 $u/2+O(u z+1)$。边界的固定宽度邻域在角内面积也为 $O(u z+1)=o(E)$。

#grid(columns:(109pt,1fr),gutter:13pt,align:horizon, [#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(75 75)\"><rect x=\"-70\" y=\"-70\" width=\"140\" height=\"140\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1.2\"/><path d=\"M-70 -62 L-22 -62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-62 -70 L-62 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -54 L-22 -54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-54 -70 L-54 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -46 L-22 -46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-46 -70 L-46 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -38 L-22 -38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-38 -70 L-38 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -30 L-22 -30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-30 -70 L-30 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 30 L-22 30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-62 22 L-62 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 38 L-22 38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-54 22 L-54 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 46 L-22 46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-46 22 L-46 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 54 L-22 54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-38 22 L-38 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 62 L-22 62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-30 22 L-30 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -62 L70 -62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M30 -70 L30 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -54 L70 -54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M38 -70 L38 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -46 L70 -46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M46 -70 L46 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -38 L70 -38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M54 -70 L54 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -30 L70 -30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M62 -70 L62 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 30 L70 30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M30 22 L30 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 38 L70 38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M38 22 L38 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 46 L70 46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M46 22 L46 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 54 L70 54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M54 22 L54 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 62 L70 62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M62 22 L62 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><rect x=\"-22\" y=\"-22\" width=\"44\" height=\"44\" fill=\"#d7f1ec\" stroke=\"none\" stroke-width=\"1\"/><g transform=\"rotate(0)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(90)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(180)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(270)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(5.7106)\"><rect x=\"-27\" y=\"-27\" width=\"54\" height=\"54\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><path d=\"M-27 -18 L27 -18\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-18 -27 L-18 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 -9 L27 -9\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-9 -27 L-9 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 0 L27 0\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M0 -27 L0 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 9 L27 9\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M9 -27 L9 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 18 L27 18\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M18 -27 L18 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /></g><rect x=\"-70\" y=\"-70\" width=\"140\" height=\"140\" fill=\"none\" stroke=\"#18374b\" stroke-width=\"1.4\"/></g></svg>"),format:"svg",width:100%)],[#set text(size:10.1pt,fill:muted)
*四重旋转分区示意*　中心的紫色网格与绿色斜堆叠同向。每条臂只需在接触外框处填一个橙色梯形，内端直接与中心网格衔接。图中只标出分区方向，省略角网格的删块及靠外端的具体填法。])

== 每臂只需一个外端
写 $xi=L'/2-x$，$eta=u/2-y$。右臂剩余区域为 $0<=eta<=u$ 且 $0<=xi<=w_c+z eta$，其中 $w_c=L'/2-M D/2-z u/2$。取 [K1] 的 $w_0=1/z-1+4(z^("3/4")+2z)$，放 $floor((w_c-w_0)/D)$ 个堆叠，使剩余梯形底宽落入 $[w_0,w_0+D)$。超过 $w_0+1$ 时留下窄缝，损耗至多 $(D-1)u=O(1)$。施用一次端部引理，再转动复制。

四臂共至多 $2L$ 堆，只有四个外端。于是总损耗至多
$ 2L z+16sqrt(2)Delta z^("−3/2")+o(E)=F(1-Delta)E+o(E). $
中心块奇偶保证总数与目标模 4 相同。按第 8 页换算，用 $A$ 替代 $2A$，余量从四元轨道删除。下界由普通装填给出。
#src[来源　#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] §2 梯形端部引理与 §6 堆叠几何")　此处改变中心的拼接方式。]

#pagebreak()
#sub[10　核查说明]
= 如何复核对原证明的改动
[K2] 的两个外端在源码中固定为 $-5,L+5$。跨轴块可同时占据两半。所有窗、流、余量估计仍定义在整个正方形上，只有一部分比较积分在中线停止。以下列出逐项替换的方法。

*相位定义的核对。* #lean("SharpWaste/ChordPhase","tileForward") 使用开块指示函数。#lean("SharpWaste/AffinePhase","纵向相位") 先规范方块角度，#lean("SharpWaste/HorizontalCharacter","横向相位") 再交换坐标。第 6 页比较的是这些原始相位。平滑只施加在方向场上。把两条路径的远端相位分别写为 $chi(m+e_i/2)$，$e_i in {0,1}$，在原相位相减式中出现的是 $(e_2-e_1)/2$，误差系数不变。

== 取样之前就固定误差
固定浪费上界 $M$ 和目标误差。先忽略 $p<gamma$ 的方向，损失至多 $O(gamma^("3/5"))$。其余方向取阈值 $a$ 在 $[gamma, (2M+2)/gamma]$ 的有限网格上，选比 $B_I/(2p)$ 大一至两个步长的网格点。具体地可取步长 $gamma$，最后令 $gamma$ 趋零。第 5 页留出的入口比例有仅依赖 $M,gamma$ 的正下界。取样误差及 $xi$ 可据此预定。对各网格点取共同的角度范围和足够小的平移比例，再选接触修剪参数，最后增大 $X$。于是可以在同一组窗上根据实际成本选择阈值。等价地，先把所有误差取到趋零，再抽取成本收敛的子列。

== 比较积分缩短后的四项检查
*端点。* 取 [K2] 的远端时用原证明。中线端点时，第 6 页用半整数距离替换整数距离。对第二条路径所用的长窗，第 4 页给出高剖面在中线为零。计算峰值时只需对这些窗取内部峰值。未遇到的窗无需验证远端为零。具体地，令每个入口的上界为 $mu+f_i$ 加该区段的高变差之半。第 6 页所说的 $b_p$ 可取此上界除以 $e$。配对的第二标签推前测度至多为 $(1+O(e))$ 倍长度测度，故
$ integral b_p dif b/R <= O(mu/e)+(1+O(e))(P_S/2+O(xi M)). $
这里 $mu/e=X^(-1)$。此写法可直接核对 #sp("PeakSample","PeakSample") 和 #sp("PeakIntegral","PeakIntegral")。

*小差与大角。* 两角均不超过 $H_0$ 时，正割正差至多 $((g_1+g_2)/2+2H_0^3) abs(g_2-g_1)$。小角项取到任意小的系数，三次项除以 $e$ 后趋零。两角都大的部分由 [K2] 的分离配对估计控制。配对测度只是限制在子区段上，两个边际的上界、平移间距和平坦性都保留。以剖面替换真实角的正误差同样受原整段的非负积分控制。

*回落。* 短窗仍是原来的竖向窗，使用原来的两种符号掩码，其和不超过 1。对 $S$ 的两端各取单位长度线性过渡，门函数支撑在开区间内，总变差至多 2。可预先排除距中线 2 以内的样本。端部带内损失至多 $O(e R)/(h E)=o(1)$，因所选高度集长度为 $O(R)$。原截面界 $O(X^23 e)=o(E)$ 控制分部积分误差。

*归一化。* 长窗权重在变差成本里按入口宽度 $U$ 计，原截面权重与之的差别已由共同估计的乘性余量吸收。对配对差积分，$h e E=lambda R$。新引入的回绕误差最多把原先该项的常数乘二，选取更小的 $lambda$ 即可。整个推导不依赖把一个实际排布变成更规则的排布。
#src[源码　#sp("TestSpan","单段计算")　#sp("EnergyBudget","峰值与相位")　#sp("JumpBudget","正跳")　#sp("Span","门函数")　#sp("PairAngle","配对差")　#sp("FiniteEnergy","最终误差")　#sp("AllSpans","选择次序")]

#pagebreak()
#sub[11　单条中线的临界区]
= 单镜轴的两种构造何时交换优劣
设 $V$ 只要求关于竖直中线的反射，$k=floor(sqrt(n))$。记
$ alpha=2^("2/5") A, quad beta=2^("3/5") A, quad nu_n=(n-k^2)/n^("3/10"). $
#boxnote[在同样的估计下，单镜轴对应的统一加性公式为
$ n^("1/5")(s_V(n)-sqrt(n)) = min((alpha+beta)/2 d_n^("2/5"), alpha+nu_n/2)+o(1). $
特别地，从 $k^2$ 开始多放一块，首项系数是 $alpha approx 6.826$。两种策略在 $nu_n -> beta-alpha approx 1.015$ 时并列。]

这个式子里，第一项对应横纵两个方向都用倾斜带，第二项对应只利用新增的高度。两者比较的是边长超出面积下界的量。要换算成对称性代价，还应减去普通问题的 $A d_n^("2/5")$。

== 单方向装填可以更省
第 8 页的双方向矩形构造给出第一项，对 $d_n->0$ 用第 3 页的统一带界。若试探边长达到下一整数，则用网格。奇数边长可删一块在镜轴上的块，偶数边长可把横向居中的一对改成居中的单块。其余都按镜像对删除。

第二项仅在 $nu_n$ 有界时可能更优。对非平方数取
$ L=k+(alpha+nu_n+epsilon)k^("−2/5"). $
在框内居中使用宽 $k$、高 $L$ 的矩形。把宽度按 $k$ 的奇偶分成两个整数半宽，必要时在中线留一列正放块。每半只在顶端放一条长约 $k/2$、缩短量为 $1-(L-k)$ 的带，其余都是整数网格。两带损耗合计不超过 $(alpha+o(1))k^("3/5")$。矩形面积 $k L$ 足以装下目标并留出修正奇偶的余量。减去 $sqrt(n)=k+(nu_n/2+o(1))k^("−2/5")$，令 $epsilon$ 趋零即得第二项。

== 混合方向也不能更省
只需处理最优边长 $L=k+r$ 且 $r->0^+$ 的非平方数。若 $c=r k^("2/5")->infinity$，两方向合格比例趋于 1，第 8 页给 $liminf w>=alpha+beta$。若 $c$ 有界，取收敛子列并用同一符号记极限。按第 7 页，竖线在左右两半各取样，阈值为 $B_I/p_v$。水平线在全宽取样，阈值为 $B_h/(4p_h)$。因此
$ w-sigma >= alpha p_v^("3/5") + beta p_h^("3/5"), quad
sigma>=c (2-p_v-p_h). $
若 $c<alpha$，由 $w<=2c$ 推出两比例均为零，再用条纹外空隙下界排除。故 $c>=alpha$。由 $p^("3/5")>=p$，
$ 2c-nu=w >= min(c,alpha)+min(c,beta). $
当 $alpha<=c<=beta$ 时得 $c>=alpha+nu$，当 $c>=beta$ 时得 $c>=(alpha+beta+nu)/2$。减去 $nu/2$ 即与两种上界的较小值吻合。这里分支判定针对首项，不能据此断定有限规模最优排布的具体几何形状。
#src[依赖　第 3 页的矩形带，第 4–6 页的单侧用法，第 7 页的预留与条纹外估计。]

#pagebreak()
#sub[12　推论与参考材料]
= 哪些问题已经分开
== 几乎所有规模的最优解都失去坐标镜像
固定 $0<eta<1/2$，先限制 $sqrt(n)$ 的小数部分在 $[eta,1-eta]$。第 8 页的单镜轴倍率大于 1，紧致性给出这个区间内一致的严格损失。每个 $[k^2,(k+1)^2)$ 中，被排除的整数至多 $4eta k+O(1)$。令 $eta$ 趋零，得到自然密度为 1 的规模集合，其上没有最优排布带水平或竖直镜轴。

把第 3 页的单象限构造用于整个框，可保留一条对角镜轴和普通首项。按第 8 页用 $A$ 代替 $2A$ 反演，若达到整数边长则直接用网格。两种情形都先删至多一个对角线固定块调整奇偶，再删二元轨道。因此若只要求存在某种非平凡对称，所有规模的代价都是 $o(n^("−1/5"))$。第 9 页给出四重旋转的相似结论。首项相同仍可能有更低阶的损失，因而尚不能断言最优解最终没有任何非平凡对称性。

== 随机取一个可全对称装填的规模
从 $1<=n<=N$ 且 $n equiv 0,1 (mod 4)$ 的整数中均匀选取。每行 $k^2<n<=(k+1)^2$ 内，$d_n$ 落在固定区间 $[u,v] subset.eq [0,1]$ 的可行整数有 $k(v-u)+O(1)$ 个。求和后，$d_n$ 趋于均匀分布。由第 1 页，$Z=n^("1/5") Delta_(D_4)(n)$ 满足
$ lim_(N -> infinity) Pr(Z<=x)=(x/A)^("5/2") quad (0<=x<=A), quad lim_(N->infinity) bb(E) Z=5 A/7. $
均值只用到一致有界性。计算分布时可以先删去两端任意小的固定比例，因此这项结论也无需临界区下界。

== 整体复制的密度一推论
本段只用 [K3] 的普通边长公式。取 $g(m)=s(m)-sqrt(m)$。对每个固定 $eta>0$，在 $d_m>=eta$ 上，同时对所有整数 $q>=2$ 有
$ g(q^2 m)/(q g(m)) <= q^("−7/5") (d_(q^2m)/d_m)^("2/5")+o_eta(1)<=1/q+o_eta(1). $
因为 $q ceil(sqrt(m))$ 是整数，故 $d_(q^2m)<=q d_m$。余项的一致性来自 $q^2 m>=m$ 和分母中 $d_m$ 的正下界。因此除一个自然密度为零的集合外，所有倍数同时满足 $s(q^2 m)<q s(m)$。这把前一份笔记的正下密度结论推进到密度一，仍然允许无穷多个例外。

== 原始来源
#set text(size:10.1pt)
#set par(leading:0.70em,spacing:0.82em)
Hakan Karakuş 的工作稿与源码固定到以下同一次提交。页末绿色文字可点击。
#block(inset:6pt,fill:rgb("#edf3f6"))[#text(font:"DejaVu Sans Mono",size:9pt)[#link("https://github.com/Hakkush-07/square-packing/tree/"+sha)[#sha]]]

#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] A four-orientation upper bound for square packing")。§§2、6、7 给出梯形端部、斜堆叠及靠近整数时的一致上界。

#ref("papers/sharp-waste-at-a-fixed-fractional-part.tex","[K2] Sharp waste at a fixed fractional part")。§§2–5 给出六项变差估计、起点选线、路径相位和回落估计。

#ref("papers/the-first-extra-square-and-the-waste-transition.tex","[K3] The first extra square and the waste transition")。§§2–5 给出临界区的预留、稳定性、全区间结果及普通边长公式。

#link("https://evand.github.io/square-packing/problems.html")[#text(fill:teal)[Evan Daniel，Square Packing Atlas · Open Problems，§4]]。此处讨论复制与最优装填的对称性。未检索到与本稿镜像首项相同的公开证明。检索范围有限，尚未确认首创性。
