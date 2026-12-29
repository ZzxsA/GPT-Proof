#let ink = rgb("#162f3b")
#let teal = rgb("#00685e")
#let plum = rgb("#654194")
#let muted = rgb("#4b6373")
#let rule = rgb("#cedddc")
#let N = ("Libertinus Serif","Noto Serif CJK SC")
#let H = ("DejaVu Sans","Noto Sans CJK SC")
#set document(title:"正方形装填的对称性代价与倾角",author:("Ziwei Hong","GPT (OpenAI), AI contributor"))
#let go(n,t) = link(label("pg"+str(n)))[#text(fill:plum)[#t]]
#let parts = ((1,"导读"),(4,"上界构造"),(8,"下界与系数"),(13,"取等条件"),(17,"推论"),(18,"附录 A  /  局部比较"),(24,"附录 B  /  例外规模"),(27,"记号与文献"))
#set page(paper:"a4",margin:(top:21mm,bottom:21mm,x:20mm),
 header:context [
 #let n=counter(page).get().first()
 #let part=parts.filter(p=>p.first()<=n).last()
 #set text(font:H,size:9pt,weight:"bold",fill:teal)
 #go(part.first())[正方形装填   /   #part.last()] #h(1fr) 离散几何　·　单位正方形装填
 #v(2pt)#line(length:100%,stroke:.52pt+rule)],
 footer: [
 #line(length:100%,stroke:.55pt+rule)#v(2pt)
 #set text(font:H,size:8.9pt,fill:muted)
 #go(1)[导读]　/　#go(2)[定理]　/　#go(27)[记号与文献] #h(1fr) 研究稿 v3　·　2026.12.29　　 #context counter(page).display("1 / 1",both:true)])
#set text(font:N,size:12pt,lang:"zh",fill:ink)
#set par(justify:true,leading:.92em,spacing:1.14em)
#show heading.where(level:1): it => block(above:0pt,below:14pt)[#text(font:H,size:21pt,weight:"bold",fill:ink)[#it.body]]
#show heading.where(level:2): it => block(above:17pt,below:8pt)[#text(font:H,size:13.3pt,weight:"bold",fill:teal)[#it.body]]
#show math.equation.where(block:true):set block(above:10.5pt,below:10.5pt)
#let sub(t)=block(above:0pt,below:9pt,sticky:true)[#text(font:H,weight:"bold",size:9.5pt,fill:plum)[#t]]
#let boxnote(t)=block(width:100%,inset:(x:12pt,y:10pt),fill:rgb("#ecf6f3"),radius:2pt,stroke:(left:2pt+teal))[#t]
#let aside(t)=block(width:100%,inset:(x:10pt,y:9pt),fill:rgb("#f5f1f9"),radius:2pt)[#text(size:10.9pt,fill:plum)[#t]]
#let cap(t)=align(center)[#text(font:H,size:9.45pt,fill:muted)[#t]]
#let proof(t)=block(width:100%,inset:(x:10pt,y:9pt),fill:rgb("#f1f5f7"),radius:2pt)[#text(size:11.1pt)[#t]]
#let src(t)=block(above:11pt)[#set text(font:H,size:9.1pt,fill:muted)
#set par(leading:.68em)
#t]
#let hl(t)=text(font:H,weight:"bold",fill:teal)[#t]
#let tbl(columns,sz:10.8pt,pad:5.4pt,..cells)=block(width:100%)[
 #set text(size:sz)
 #set par(leading:.7em)
 #show table.cell.where(y:0):set text(font:H,size:10pt,weight:"bold",fill:white)
 #table(columns:columns,align:(x,y)=>if x==0{left+horizon}else{center+horizon},stroke:none,
  fill:(x,y)=>if y==0{teal}else if calc.odd(y){rgb("#edf5f3")}else{rgb("#f7f9fa")},
  inset:(x:5pt,y:pad),..cells)]
#let lineitem(n,s,t)=block(width:100%,above:10pt,below:10pt)[
 #grid(columns:(60pt,105pt,1fr),gutter:7pt,align:horizon,
 [#text(size:10pt,font:H,weight:"bold")[#go(n)[#s]]],[#text(size:11pt,font:H,weight:"bold")[#go(n)[#t.first()]]],[#text(size:10.7pt,fill:muted)[#t.last()]])]
#let tab(..cells)=tbl((1.6fr,.7fr,.7fr,1.1fr,1.4fr),..cells)
#let sha = "67b915fc4a47e7d2af7c763e2f30c10cb22c62d8"
#let repo = "https://github.com/Hakkush-07/square-packing/blob/"+sha + "/"
#let ref(path,t) = link(repo + path)[#text(fill:teal)[#t]]
#let lean(path,t) = ref("SquarePacking/WastedSpace/"+path+".lean",t)
#let sp(path,t) = lean("SharpWaste/Spans/"+path,t)
#let ch(path,t) = lean("SharpWaste/Charging/"+path,t)
#let tr(path,t) = lean("Transition/"+path,t)
#let srcg(path,t)=ref("SquarePacking/Geometry/"+path+".lean",t)
#let sw(path,t)=lean("SharpWaste/"+path,t)


#set par(leading:.92em,spacing:1.14em)
#sub[导读　/　一个例子与阅读路线]
= 正方形装填的对称性代价与倾角 <pg1>
#text(size:10.8pt,fill:muted)[Ziwei Hong　·　GPT (OpenAI), AI contributor]

把 $n$ 个单位正方形装进一个尽可能小的正方形。每块可以旋转，边界可以接触，内部不能重叠。下文把小正方形的边与外框平行称为“正放”。若要求整个排布在镜像或旋转后保持不变，外框的边长要多留多少？

#boxnote[*先看 $n=k^2+1$。* 把偶数 $k$ 的 $k times k$ 网格拆开，再加一块，允许全部重排。当 $k$ 趋于无穷时，普通排布的边长比 $k$ 多约 $5.17 k^("−2/5")$。四重旋转不改变首项。单中线反射把系数提高到约 $6.83$，双中线反射或全对称提高到约 $10.35$。双中线与普通排布之差约为 $5.17 k^("−2/5")$，这才是对称性代价。]

== 为什么两种对称会有不同的代价
#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"453\" height=\"89\" viewBox=\"0 0 453 89\"><g transform=\"translate(57 44)\"><rect x=\"-40\" y=\"-40\" width=\"80\" height=\"80\" stroke=\"#48616a\" stroke-width=\"1.1\" fill=\"#f3f8f7\"/><circle cx=\"28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"5.4\" fill=\"none\" stroke=\"#007568\" stroke-width=\".8\"/></g><g transform=\"translate(170 44)\"><rect x=\"-40\" y=\"-40\" width=\"80\" height=\"80\" stroke=\"#48616a\" stroke-width=\"1.1\" fill=\"#f3f8f7\"/><path d=\"M0 -40 L0 40\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><circle cx=\"-28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"5.4\" fill=\"none\" stroke=\"#007568\" stroke-width=\".8\"/></g><g transform=\"translate(283 44)\"><rect x=\"-40\" y=\"-40\" width=\"80\" height=\"80\" stroke=\"#48616a\" stroke-width=\"1.1\" fill=\"#f3f8f7\"/><path d=\"M0 -40 L0 40\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><path d=\"M-40 0 L40 0\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><circle cx=\"-28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"-28\" cy=\"-11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"-11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"5.4\" fill=\"none\" stroke=\"#007568\" stroke-width=\".8\"/></g><g transform=\"translate(396 44)\"><rect x=\"-40\" y=\"-40\" width=\"80\" height=\"80\" stroke=\"#48616a\" stroke-width=\"1.1\" fill=\"#f3f8f7\"/><path d=\"M0 -40 L0 40\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><path d=\"M-40 0 L40 0\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><path d=\"M-40 -40 L40 40\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><path d=\"M-40 40 L40 -40\" fill=\"none\" stroke=\"#7951a2\" stroke-dasharray=\"3 2.4\"/><circle cx=\"-28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"-11\" cy=\"28\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"-28\" cy=\"-11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"-11\" cy=\"-28\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"-11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"11\" cy=\"-28\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"11\" cy=\"28\" r=\"3.8\" fill=\"#007568\"/><circle cx=\"28\" cy=\"11\" r=\"5.4\" fill=\"none\" stroke=\"#007568\" stroke-width=\".8\"/></g></svg>"), format:"svg",width:100%)
#grid(columns:(1fr,1fr,1fr,1fr),align:center,[普通],[$V$　单中线],[$H$　双中线],[$D_4$　全对称])
#cap[圆圈标出一个一般位置的点，实点是它在指定对称下的全部像。虚线是镜轴。]

接近铺满时，大部分小正方形几乎正放，少数倾斜的区域吸收外框的非整数边长。镜轴会迫使描述倾斜程度的某些平均量在中线回到零。证明的关键是算出多一次归零的成本。四重旋转允许四条倾斜带共用同一个中心网格。

== 阅读路线
#lineitem(2,[02–03],([问题与答案],[区分边长修正和额外代价，读懂常数。]))
#lineitem(4,[04–07],([构造上界],[看不同对称下如何摆放、如何删到恰好 $n$ 块。]))
#lineitem(8,[08–12],([证明下界],[先看两种反射各自的作用，再合并两个方向。]))
#lineitem(13,[13–17],([结构与推论],[看单中线下为何至少需要九种取向，十三种就够。]))
#lineitem(18,[18–23],([附录 A],[逐步核查选线、分段、误差与极限。]))
#lineitem(24,[24–26],([附录 B],[单独讨论偶数平方少一块的情形。]))

#aside[正文沿用 Karakuş 工作稿中的估计。新增证明尚待独立复核，未作 Lean 形式化。页码和页脚可点击，记号与原文链接见#go(27)[第 27 页]。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[主结果　/　定理 1]
= 哪个量才是对称性代价 <pg2>
记普通排布的最小边长为 $s(n)$，要求排布在群 $G$ 下不变时为 $s_G (n)$。允许固定块和额外的对称性。面积给出共同下界 $t=sqrt(n)$。定义
$ Delta_G (n)=s_G (n)-s(n), quad d_n=ceil(t)-t, quad nu_n=(n-floor(t)^2)/n^("3/10"). $
$d_n$ 衡量离上方整数还差多远。$nu_n$ 衡量从下方平方数起多装了多少块。两者在完全平方数处都为零。定义
$ A=10/3 dot.op 3^("2/5") approx 5.173, quad alpha=2^("2/5") A, quad beta=2^("3/5") A. $
#boxnote[*定理 1　最小边长。* 在#go(27)[第 27 页]所列前作估计下，沿表中整数范围令 $n->infinity$，
$ s_G (n)=sqrt(n)+b_G (n)n^("−1/5")+o(n^("−1/5")). $]
#tbl((1.22fr,2.14fr,1.38fr),pad:6pt,
[对称要求],[边长修正系数 $b_G (n)$],[适用规模],
[普通　[K3]],[$A d_n^("2/5")$],[全部],
[#go(7)[$C_4$ 四重旋转]],[$A d_n^("2/5")$],[$n equiv 0,1$（模 4）],
[#go(6)[$V$ 竖直中线]],[$min((alpha+beta)/2 d_n^("2/5"),alpha+nu_n/2)$],[全部],
[#go(5)[$H$ 两条中线]],[$2A d_n^("2/5")$],[除 $(2k)^2-1$ 外],
[#go(4)[$D_4$ 全部对称]],[$2A d_n^("2/5")$],[$n equiv 0,1$（模 4）])
紫色名称链接到构造。四分之一转使非中心块组成四元轨道，中心至多一块，故余数只能是 0 或 1。反过来，可在足够大的奇数网格上选取对角线四元轨道并按需保留中心。

== 从表中减去普通项
$ n^("1/5") Delta_G (n)=b_G (n)-A d_n^("2/5")+o(1). $
例如，若 $sqrt(n)$ 的小数部分趋于 $r_0 in (0,1)$，则双中线与全对称的归一化代价都趋于 $A(1-r_0)^("2/5")$，单中线趋于 $((alpha+beta)/2-A)(1-r_0)^("2/5")$。若 $d_n->0$，定理只给出加性误差，不能由此得到相对误差。

#boxnote[*最坏代价的紧阶。* 在 $N<=n<=2N$ 的可行规模中，双中线与全对称的最大额外代价都是 $Theta(N^("−1/5"))$。全对称下还能确定首项系数为 $A$。证明见#go(11)[第 11 页]。完全平方数上的代价始终为零。]

#aside[*唯一留出的规模族。* $H$ 下的 $n=(2k)^2-1$ 必有中心块。当中心块正放时，#go(24)[第 24 页]的命题 3 给出的系数趋于 $2A$，尽管 $d_n->0$。中心块倾斜 $45 degree$ 的一般情形仍未解决。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[主结果　/　从边长转向面积]
= 证明分成哪两步 <pg3>
固定块数时要找最小边长。做几何比较时，先固定外框边长 $L$，看还能剩下多少空隙。记
$ W=L^2-n, quad E=L^("3/5"), quad w=W/E. $
$W$ 是某个排布留下的空隙面积，下文也称浪费。$W_G (L)$ 是固定 $L$、块数自由时满足 $G$ 的最小浪费。

== 第一步　摆得下给出上界
只要在试探边长里装下足够多的块，再按对称轨道删到恰好 $n$ 块，就能证明 $s_G (n)<=L$。镜像下删去一块可能要求同时删去它的像，所以“至少有 $n$ 块”本身还不够。#go(5)[第 5 页]给出余数处理。

== 第二步　任何摆法都要留空隙
设 $L=k+r$，$k=floor(L)$，$0<=r<1$。先考虑 $r->r_0 in (0,1)$，称为*固定非整数小数部分*。前作 [K2] 给出普通排布的基准
$ frac(W_"min" (L),E) -> F(r_0), quad F(r_0)=2A(1-r_0)^("2/5"). $
我们的目标是证明，在双中线或全对称下，右侧至少要乘 2。#go(8)[第 8 页]将这个 2 分解为两种反射分别强制的倍率。#go(12)[第 12 页]再处理 $r$ 从正侧趋零的情形。

#boxnote[*从面积换回边长，系数为什么减半？* 当 $W=O(E)$，有 $L/sqrt(n)->1$，而
$ n^("1/5")(L-sqrt(n))= W/E dot.op frac(n^("1/5")L^("3/5"),L+sqrt(n))=w/2+o(1). $
因此 $w$ 的下界 $4A(1-r_0)^("2/5")$ 正好对应#go(2)[第 2 页]的边长系数 $2A(1-r_0)^("2/5")$。]

== 一个容易混淆的取整
用 $K_L=ceil(L)$、$Delta=K_L-L$ 描述构造，用 $K_n=ceil(sqrt(n))$、$d_n=K_n-sqrt(n)$ 描述目标块数。若 $sqrt(n)$ 的小数部分趋于 $(0,1)$ 内的常数，最优边长与它只差 $o(1)$，两者小数部分同极限。临近整数时要逐一核对取整方向。

#aside[*核查定理 1 时分三种情形。* $d_n$ 趋于开区间 $(0,1)$ 内的一点，用#go(11)[第 11 页]。$d_n->0$ 时，表内各项都趋零，面积下界已足够。$d_n->1$ 时，目标块数刚越过平方数，转至#go(12)[第 12 页]。一般序列可取收敛子列逐一处理。]

#src[前作　#lean("Row","[K3] 普通边长展开")　#ref("papers/sharp-waste-at-a-fixed-fractional-part.tex","[K2] 固定小数部分的浪费")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[上界　/　双中线与全对称]
= 从一条倾斜带到四个象限 <pg4>
#grid(columns:(110pt,110pt,1fr),gutter:12pt,align:horizon,
[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(5 5)\"><rect x=\"0\" y=\"0\" width=\"103\" height=\"103\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M17.166666666666668 0 L17.166666666666668 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L103 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L103 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M51.5 0 L51.5 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 51.5 L103 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M68.66666666666667 0 L68.66666666666667 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 68.66666666666667 L103 68.66666666666667\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M85.83333333333333 0 L85.83333333333333 103\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 85.83333333333333 L103 85.83333333333333\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"103\" width=\"103\" height=\"37\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M9.3 103 L12.3 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 103 L22.6 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 103 L32.9 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 103 L43.2 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M50.5 103 L53.5 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M60.8 103 L63.8 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M71.1 103 L74.1 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M81.4 103 L84.4 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M91.7 103 L94.7 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"103\" width=\"103\" height=\"37\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M9.3 103 L12.3 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 103 L22.6 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 103 L32.9 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 103 L43.2 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M50.5 103 L53.5 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M60.8 103 L63.8 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M71.1 103 L74.1 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M81.4 103 L84.4 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M91.7 103 L94.7 140\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"103\" y=\"103\" width=\"37\" height=\"37\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L140 140\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g></svg>"),format:"svg",width:100%)],[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(75 75)\"><g transform=\"scale(1,1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(1,-1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(-1,1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><g transform=\"scale(-1,-1)\"><rect x=\"0\" y=\"0\" width=\"51.5\" height=\"51.5\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1\"/><path d=\"M8.583333333333334 0 L8.583333333333334 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 8.583333333333334 L51.5 8.583333333333334\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M17.166666666666668 0 L17.166666666666668 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 17.166666666666668 L51.5 17.166666666666668\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M25.75 0 L25.75 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 25.75 L51.5 25.75\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M34.333333333333336 0 L34.333333333333336 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 34.333333333333336 L51.5 34.333333333333336\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M42.916666666666664 0 L42.916666666666664 51.5\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><path d=\"M0 42.916666666666664 L51.5 42.916666666666664\" stroke=\"#8ea6b6\" stroke-width=\"0.7\" /><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><g transform=\"matrix(0 1 1 0 0 0)\"><rect x=\"0\" y=\"51.5\" width=\"51.5\" height=\"18.5\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><path d=\"M4.15 51.5 L7.15 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M9.3 51.5 L12.3 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M14.45 51.5 L17.45 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M19.6 51.5 L22.6 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M24.75 51.5 L27.75 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M29.9 51.5 L32.9 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M35.05 51.5 L38.05 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M40.2 51.5 L43.2 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /><path d=\"M45.35 51.5 L48.35 70.0\" stroke=\"#087d72\" stroke-width=\"0.75\" /></g><rect x=\"51.5\" y=\"51.5\" width=\"18.5\" height=\"18.5\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M0 0 L70 70\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"4 3\"/></g><path d=\"M-70 0 L70 0\" stroke=\"#18374b\" stroke-width=\"1.7\" /><path d=\"M0 -70 L0 70\" stroke=\"#18374b\" stroke-width=\"1.7\" /></g></svg>"),format:"svg",width:100%)],[#set text(size:10.1pt,fill:muted)
*只需构造一个象限。* 蓝灰色是整数网格，绿色是两条倾斜带，紫色小角递归填充。左图沿对角线对称，右图把四个象限拼合。图中省略宽 1 的中心十字。])

把网格角朝向框心，再沿两条中线镜像复制。象限自身的对角镜轴使整个排布保留全部八种对称。下面算出每个象限付出的空隙面积。

== 矩形带为什么只损失长度的五分之三次方
以下将 $delta$ 用作矩形带在短边方向相对整数的缩短量。采用 [K1, §§2,6,7] 的端部引理与堆叠法。长度为 $l$、短边为 $h=j-delta$，取正整数 $m$，$z=1/m$，$D=sqrt(1+z^2)$，并取
$ j=ceil(delta+(delta+z)/(D-1)), quad u=(j+z)/D. $
于是 $0<=h-u<=z^2$，$h=2delta z^(-2)+O(z^(-1))$。每个倾斜堆叠有 $j$ 块，横向占距 $D$，损耗 $u D-j=z$。两端各有一个宽度随高度线性变化的梯形，单端损耗至多 $(2+o(1))sqrt(2z)u+O(m)$。取 $z$ 为最接近 $(12sqrt(2)delta/l)^("2/5")$ 的整数倒数。若 $delta$ 有正下界，整带损耗至多
$ l z+8sqrt(2)delta z^("−3/2")+o(l^("3/5")) = A delta^("2/5") l^("3/5")+o(l^("3/5")). $
此处 $l$ 可以换成相差 $O(l^("4/5"))$ 的参考长度选斜率，首项不变。若 $delta->0$，按 [K1, §7] 再限制 $m<=sqrt(l/32)$（向下取整，常数可收紧），损耗为 $o(l^("3/5"))$，且短边仍为 $O(l^("4/5"))$。整数边长时可直接用网格。

== 合计八条带
取 $kappa=K_L mod 2$，$y=(L-kappa)/2$。若 $kappa=1$ 留宽 1 的十字，中心及四臂放正放块，端点总损失小于 4。每个象限边长 $y=(K_L-kappa)/2-Delta/2$。在一角铺边长 $g=y-h$ 的整数网格，先按参考长度 $y$ 及 $delta=Delta/2$ 选斜率，再定 $h$。在网格两侧铺一条 $g times h$ 带及其对角镜像。

记 $D_0(y)$ 为边长 $y$、保持对角镜轴的最小浪费。余下 $h times h$ 角落重复上一步。由 $D_0(y)<=C y^("3/5")+D_0(h)$ 和 $h=O(y^("4/5"))$，小尺寸用网格起步，归纳得 $D_0(y)=O(y^("3/5"))$。角落仅花 $O(L^("12/25"))=o(E)$。四个象限共计
#boxnote[$ W_(D_4) (L) <= 4 dot.op 2 A (Delta/2)^("2/5") (L/2)^("3/5")+o(E)
= 4 A Delta^("2/5") E +o(E). $]
#src[来源　#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] 端部损耗及原始两带构造")　#lean("FourAngles/Envelope","统一估计")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[上界　/　块数校正]
= 怎样删到恰好 $n$ 块 <pg5>
一次群作用产生的全部像组成一个*轨道*。删一个完整轨道仍保留对称性。#go(4)[第 4 页]的整数核心沿对角线提供 $Theta(L)$ 个四元轨道，足以删掉 $O(L^("3/5"))$ 块。关键是先把块数调到与 $n$ 模 4 同余。

== 试探边长小于上方整数
取任意固定 $epsilon>0$，写 $K=K_n$。双中线与全对称都试用
$ L=min(K,t+(2A d_n^("2/5")+epsilon)t^("−2/5")). $
若 $L<K$，则 $K_L=K$，$Delta=K-L<=d_n$。由#go(4)[第 4 页]，
$ L^2-n=(4A d_n^("2/5")+2epsilon+o(1))E, quad W_(D_4) (L)<=4A d_n^("2/5")E+o(E). $
至少有 $epsilon E$ 块余量。在框心清空一个小网格，$K$ 偶时取 $4 times 4$，奇时取 $3 times 3$。全对称时居中补 0 或 1 块，双中线时可沿水平轴居中补 0 至 3 块。再删四元轨道。

== 试探边长恰好是整数
此时从 $K times K$ 网格删去 $q=K^2-n=O(K^("3/5"))$ 块。若 $K$ 为奇数，全对称可按需删中心块，双中线还可再删一对轴上块。若 $K$ 为偶数，先按下表操作。
#tbl((1.1fr,1.15fr,2.05fr,1.1fr),pad:8pt,
[$q mod 4$],[先减少],[中心调整],[可用群],
[0],[0 块],[保持原样],[$H,D_4$],
[2],[2 块],[$2 times 2$ 改放居中一对],[$H$],
[3],[3 块],[$2 times 2$ 改放居中一块],[$H,D_4$],
[1 且 $q>=5$],[5 块],[$4 times 4$ 改放 11 块],[$H$])

#grid(columns:(108pt,1fr),gutter:15pt,align:horizon,[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"130\" height=\"130\" viewBox=\"0 0 130 130\"><rect x=\"1\" y=\"1\" width=\"128\" height=\"128\" stroke=\"#657781\" fill=\"#f4f6f7\"/><path d=\"M65 0V130 M0 65H130\" stroke=\"#8053a6\" stroke-dasharray=\"4 2\"/><rect x=\"49\" y=\"49\" width=\"32\" height=\"32\" stroke=\"#6f489d\" stroke-width=\".9\" fill=\"#dfd2f1\" fill-opacity=\".8\"/><rect x=\"49\" y=\"81\" width=\"32\" height=\"32\" stroke=\"#6f489d\" stroke-width=\".9\" fill=\"#dfd2f1\" fill-opacity=\".8\"/><rect x=\"49\" y=\"17\" width=\"32\" height=\"32\" stroke=\"#6f489d\" stroke-width=\".9\" fill=\"#dfd2f1\" fill-opacity=\".8\"/><rect x=\"81\" y=\"97\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"81\" y=\"65\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"81\" y=\"33\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"81\" y=\"1\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"17\" y=\"97\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"17\" y=\"65\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"17\" y=\"33\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/><rect x=\"17\" y=\"1\" width=\"32\" height=\"32\" stroke=\"#036c64\" stroke-width=\".9\" fill=\"#b9e6da\" fill-opacity=\".8\"/></svg>"), format:"svg",width:100%)],[#set text(size:10.9pt)
*左图的 11 块。* 紫色三块以框心和 $(0,plus.minus 1)$ 为中心。绿色八块由 $(1,1/2)$ 和 $(1,3/2)$ 各自的四元轨道给出。

只剩 $K$ 偶且 $q=1$。此时试用 $K+(2A+epsilon)K^("−2/5")$，仍得同阶上界。为何另列这一族，见#go(24)[第 24 页]。])

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[上界　/　单条竖直镜轴]
= 两种构造，取较小的边长 <pg6>
只有竖直镜轴时，左、右半框必须互为镜像。两种做法的区别在于，是否让半框的宽度也用到非整数的部分。

#grid(columns:(217pt,1fr),gutter:12pt,align:horizon,[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"236\" height=\"106\" viewBox=\"0 0 236 106\"><g transform=\"translate(6 3)\"><rect x=\"0\" y=\"0\" width=\"100\" height=\"100\" fill=\"#fff\" stroke=\"#36626a\"/><g transform=\"translate(0 0)\"><rect x=\"0\" y=\"0\" width=\"100\" height=\"100\" fill=\"#e6edf2\" stroke=\"#536d7d\"/><path d=\"M0 0H17V100H0Z M83 0H100V100H83Z\" stroke=\"#0f7969\" fill=\"#a6dccc\"/><rect x=\"17\" y=\"0\" width=\"66\" height=\"20\" stroke=\"#6b4392\" fill=\"#d9c9f0\"/><path d=\"M50 0V100\" stroke=\"#643f92\" stroke-width=\"1.6\" stroke-dasharray=\"4 2\"/></g></g><g transform=\"translate(131 3)\"><rect x=\"0\" y=\"0\" width=\"100\" height=\"100\" fill=\"#fff\" stroke=\"#36626a\"/><g transform=\"translate(5 0)\"><rect x=\"0\" y=\"0\" width=\"90\" height=\"100\" fill=\"#e6edf2\" stroke=\"#536d7d\"/><rect x=\"0\" y=\"0\" width=\"90\" height=\"20\" stroke=\"#6b4392\" fill=\"#d9c9f0\"/><path d=\"M45 0V100\" stroke=\"#643f92\" stroke-width=\"1.6\" stroke-dasharray=\"4 2\"/></g></g></svg>"), format:"svg",width:100%)],[#set text(size:10.9pt,fill:muted)
*左图*　每半框有一条绿色竖带和一条紫色顶带。两条带各自吸收一个方向的非整数长度。

*右图*　两侧留白，宽度取整，每半框只需一条顶带。示意图未按比例绘制，省略中心列。])

== 构造一　用满外框
令 $kappa=K_L mod 2$，中线留宽 $kappa$ 的正放列，端部损失 $O(1)$。每半框宽 $(L-kappa)/2$、高 $L$。把竖带放在外侧，长为 $L$，短边相对整数缩短 $Delta/2$。顶带跨整数核心宽度，短边缩短 $Delta$。先以 $L,L/2$ 为参考长度分别选斜率，再定带宽和整数核心。由#go(4)[第 4 页]，两半共损耗
$ 2 A ((Delta/2)^("2/5")L^("3/5")+Delta^("2/5")(L/2)^("3/5"))+o(E)
=(alpha+beta)Delta^("2/5") E+o(E). $
在#go(5)[第 5 页]的试探式中将 $2A$ 换成 $(alpha+beta)/2$ 即得第一项。若需调整奇偶，有中心列时删去一个轴上块。否则把紧邻中线的一对正放块换成一个居中块。其余按镜像对删除。整数网格也可这样处理。

== 构造二　只用整数宽度
只须考虑 $n$ 非平方且 $nu_n$ 有界。令 $k=floor(t)$，取
$ L=k+(alpha+nu_n+epsilon)k^("−2/5"). $
在正方形内居中使用宽 $k$、高 $L$ 的矩形。按 $k$ 的奇偶留出中心列，两半宽度均为整数。每半的顶带长约 $k/2$、缩短量为 $1-(L-k)$，其余铺网格。两带损耗共至多 $(alpha+o(1))k^("3/5")$，而 $k L-n=(alpha+epsilon+o(1))k^("3/5")$，足以调整奇偶。

#boxnote[由 $t=k+(nu_n/2+o(1))k^("−2/5")$，第二种构造的边长修正系数至多 $alpha+nu_n/2+o(1)$。两种构造取小给出上界。#go(12)[第 12 页]说明为何不能再省。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:.82em,spacing:1em)
#sub[上界　/　四重旋转]
= 四条倾斜带共用一个中心网格 <pg7>
四条带的内端直接接到同一个斜网格上。除带内损耗外，只需计入外框处的四个梯形端部。
若 $d_n->0$，直接用全对称上界。否则只须在 $L=K-Delta$ 且 $Delta$ 有正下界时构造。写 $K=K_L$，取#go(4)[第 4 页]的 $delta=Delta$，参考长度 $l=L$。把每堆块数 $j$ 调到与 $K$ 同奇偶，即至多加一，再按新值更新 $h,u$。此时 $B=K-j$ 为偶数，$0<=h-u<=2z^2$，先用边长 $L'=B+u$ 的框，只损失 $O(L z^2)$。

== 四臂共用一块倾斜的中心网格
以框心为原点，坐标记为 $(x,y)$。将四个边长 $B/2$ 的整数网格放在四角，留下两条宽 $u$ 的带组成的十字。取 $M$ 为至少 $u+10u z+10$ 且与 $n$ 同奇偶的最小整数。中心放一个倾斜的 $M times M$ 整数网格，其边界由
$ abs(x-z y)<=M D/2, quad abs(y+z x)<=M D/2 $
给出。两法向量垂直且模长为 $D$，因此确有四重旋转对称。该网格包含中央 $u times u$ 方形。对于 $abs(y)<=u/2$，$u/2<=x<=M D/2+z y$，第二式自动满足，因为 $u/2+z(M D/2+z u/2)<=M D/2$。右臂剩余区域因此只有一条斜界。

将与中心网格内部相交的角网格块删去。只需估算删后仍在中心网格外的空隙。每个产生这种空隙的块都接触中心网格边界。边界落在四角网格中的总长度为 $O(u z+1)$，这是因为其坐标绝对值至多 $u/2+O(u z+1)$。边界的$sqrt(2)$ 邻域在角内面积也为 $O(u z+1)=o(E)$。

#grid(columns:(109pt,1fr),gutter:13pt,align:horizon, [#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 150 150\" width=\"150\" height=\"150\"><g transform=\"translate(75 75)\"><rect x=\"-70\" y=\"-70\" width=\"140\" height=\"140\" fill=\"#eef2f7\" stroke=\"#18374b\" stroke-width=\"1.2\"/><path d=\"M-70 -62 L-22 -62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-62 -70 L-62 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -54 L-22 -54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-54 -70 L-54 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -46 L-22 -46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-46 -70 L-46 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -38 L-22 -38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-38 -70 L-38 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 -30 L-22 -30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-30 -70 L-30 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 30 L-22 30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-62 22 L-62 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 38 L-22 38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-54 22 L-54 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 46 L-22 46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-46 22 L-46 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 54 L-22 54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-38 22 L-38 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-70 62 L-22 62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M-30 22 L-30 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -62 L70 -62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M30 -70 L30 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -54 L70 -54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M38 -70 L38 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -46 L70 -46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M46 -70 L46 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -38 L70 -38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M54 -70 L54 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 -30 L70 -30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M62 -70 L62 -22\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 30 L70 30\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M30 22 L30 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 38 L70 38\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M38 22 L38 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 46 L70 46\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M46 22 L46 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 54 L70 54\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M54 22 L54 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M22 62 L70 62\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><path d=\"M62 22 L62 70\" stroke=\"#9daec0\" stroke-width=\"0.65\" /><rect x=\"-22\" y=\"-22\" width=\"44\" height=\"44\" fill=\"#d7f1ec\" stroke=\"none\" stroke-width=\"1\"/><g transform=\"rotate(0)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(90)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(180)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(270)\"><rect x=\"22\" y=\"-22\" width=\"48\" height=\"44\" fill=\"#d7f1ec\" stroke=\"#087d72\" stroke-width=\"0.9\"/><polygon points=\"70,-22 60,-22 55.6,22 70,22\" fill=\"#ffe3bd\" stroke=\"#a86114\" stroke-width=\"1\"/><path d=\"M34 -22 L29.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M39 -22 L34.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M44 -22 L39.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M49 -22 L44.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M54 -22 L49.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /><path d=\"M59 -22 L54.6 22\" stroke=\"#087d72\" stroke-width=\"0.8\" /></g><g transform=\"rotate(5.7106)\"><rect x=\"-27\" y=\"-27\" width=\"54\" height=\"54\" fill=\"#e5daf2\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><path d=\"M-27 -18 L27 -18\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-18 -27 L-18 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 -9 L27 -9\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-9 -27 L-9 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 0 L27 0\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M0 -27 L0 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 9 L27 9\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M9 -27 L9 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M-27 18 L27 18\" stroke=\"#7549a1\" stroke-width=\"0.85\" /><path d=\"M18 -27 L18 27\" stroke=\"#7549a1\" stroke-width=\"0.85\" /></g><rect x=\"-70\" y=\"-70\" width=\"140\" height=\"140\" fill=\"none\" stroke=\"#18374b\" stroke-width=\"1.4\"/></g></svg>"),format:"svg",width:100%)],[#set text(size:10.1pt,fill:muted)
*四重旋转分区示意*　中心的紫色网格与绿色斜堆叠同向。每条臂只需在接触外框处填一个橙色梯形，内端直接与中心网格衔接。图中只标出分区方向，省略角网格的删块及靠外端的具体填法。])

== 每臂只需一个外端
写 $xi=L'/2-x$，$eta=u/2-y$。右臂剩余区域为 $0<=eta<=u$ 且 $0<=xi<=w_c+z eta$，其中 $w_c=L'/2-M D/2-z u/2$。取 [K1] 的 $w_0=1/z-1+4(z^("3/4")+2z)$，放 $floor((w_c-w_0)/D)$ 个堆叠，使剩余梯形底宽落入 $[w_0,w_0+D)$。超过 $w_0+1$ 时留下窄缝，损耗至多 $(D-1)u=O(1)$。施用一次端部引理，再转动复制。

四臂共至多 $2L$ 堆，只有四个外端。于是总损耗至多
$ 2L z+16sqrt(2)Delta z^("−3/2")+o(E)=F(1-Delta)E+o(E). $
因 $n equiv 0,1 (mod 4)$ 且 $M$ 与 $n$ 同奇偶，中心网格有 $M^2 equiv n (mod 4)$ 块，其余成四元轨道。#go(5)[第 5 页]试探式将 $2A$ 换成 $A$ 即可，普通下界给出反向不等式。
#src[来源　#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] §2 梯形端部引理与 §6 堆叠几何")　此处改变中心的拼接方式。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[下界　/　几何直觉]
= 一条镜轴，两种作用 <pg8>
取一条竖直样本线。约定 $b$ 是沿线高度，$x$ 是横坐标。证明分两步。沿线观察倾角积累了多少，再从线上向左、向右追踪，观察它到达端点前怎样回落。这样，同一条镜轴对两步的影响就能分开计算。

#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"442\" height=\"110\" viewBox=\"0 0 442 110\"><g transform=\"translate(28,6)\"><rect x=\"0\" y=\"0\" width=\"164\" height=\"98\" fill=\"#f1f6f5\" stroke=\"#527087\"/><path d=\"M-4 49H168\" stroke=\"#774aa1\" stroke-dasharray=\"4 2\" stroke-width=\"1.6\"/><path d=\"M42 0V98\" stroke=\"#0b7c71\" stroke-width=\"2.2\"/><g stroke=\"#0b7c71\" fill=\"#fff\" stroke-width=\"1.5\"><circle cx=\"42\" cy=\"2\" r=\"2.6\"/><circle cx=\"42\" cy=\"49\" r=\"3\"/><circle cx=\"42\" cy=\"96\" r=\"2.6\"/></g><path d=\"M49 2 Q96 24 49 49 Q96 74 49 96\" stroke=\"#0b7c71\" fill=\"none\" stroke-width=\"1.6\"/></g><g transform=\"translate(250,6)\"><rect x=\"0\" y=\"0\" width=\"164\" height=\"98\" fill=\"#f1f6f5\" stroke=\"#527087\"/><path d=\"M82 -4V102\" stroke=\"#774aa1\" stroke-dasharray=\"4 2\" stroke-width=\"1.6\"/><path d=\"M42 0V98 M122 0V98\" stroke=\"#0b7c71\" stroke-width=\"2.2\"/><g stroke=\"#0b7c71\" fill=\"#0b7c71\"><path d=\"M8 49h68\" stroke-width=\"1.5\"/><path d=\"M7 49l5 -3v6z M77 49l-5 -3v6z\"/><circle cx=\"42\" cy=\"49\" r=\"2.7\"/></g><g stroke=\"#0b7c71\" fill=\"#0b7c71\"><path d=\"M88 49h68\" stroke-width=\"1.5\"/><path d=\"M87 49l5 -3v6z M157 49l-5 -3v6z\"/><circle cx=\"122\" cy=\"49\" r=\"2.7\"/></g></g></svg>"), format:"svg",width:100%)
#grid(columns:(1fr,1fr),gutter:20pt,
[#hl[沿线反射　$j=4$]

水平镜轴把同一条竖线的上下半段互换。用来估计角度的剖面在中点也归零。达到同一峰高的起伏要付两次变差。],
[#hl[横向反射　$m=2$]

竖直镜轴把样本线映到另一条线上。两条线各向左右作一次比较，内侧两段在中线停下。四个区段的内部互不重叠。])
#cap[紫色虚线是镜轴，绿色实线是样本线。左图的曲线只示意剖面归零，右图箭头是比较方向。]

== 每个取样方向各算一次
$j$ 表示一次峰值估计要计入的上升和下降次数，$m$ 表示一起取用的样本线数。没有沿线反射时 $j=2$，没有横向反射时 $m=1$。交换两坐标就是水平取样。
#tbl((1.5fr,1.25fr,1.25fr,1.4fr),pad:6pt,
[要求],[竖线 $(j,m)$],[横线 $(j,m)$],[固定小数部分的倍率],
[普通或 $C_4$],[$(2,1)$],[$(2,1)$],[1],
[竖直中线 $V$],[$(2,2)$],[$(4,1)$],[$(2^("2/5")+2^("3/5"))/2$],
[双中线或 $D_4$],[$(4,2)$],[$(4,2)$],[2])

#boxnote[*为什么单中线取平均？* 在普通问题中，两个方向各贡献一半。沿线反射使相应方向的下界乘 $2^("3/5")$，横向反射使它乘 $2^("2/5")$。单中线让两个方向分别乘上其中一个因子。双中线让每个方向都乘上两个因子，乘积正好为 2。#go(10)[第 10 页]推导这两个指数。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[下界　/　三个成本项]
= 把空隙面积换成角度变化 <pg9>
在倾角为 $u$ 的平行排列里，沿近竖直的块边上升一个单位高度，需要走 $sec u$。多走的路程是 $sec u-1 approx u^2/2$。[K2] 利用两端的格点相位，把总的多走距离限制在接近某个整数减 $r$ 的值。对于 $r->r_0 in (0,1)$，绝大多数竖线上的角平方积分因此至少约为 $Q=2(1-r_0)$。

== 共同的长度和角度尺度
只须考虑 $W<=M E$，其中 $M>=1$ 固定。前作取 $X=L^("1/30")$，把以下参数写成整数次幂。$d$ 和 $d_n$ 是两个不同的量。
#tbl((.74fr,1.35fr,2.9fr),pad:4.8pt,
[量],[取值],[用途],
[$d$],[$X^(-12)=L^("−2/5")$],[典型线上倾角的尺度],
[$R$],[$X^24=L^("4/5")$],[倾斜区间长度的尺度，$d^2R=1$],
[$e$],[$X^(-6)=L^("−1/5")$],[端部较大倾角的尺度，$e R=E=d L$],
[$U,mu$],[$X^2, X^(-7)$],[长窗入口宽度与分割变差的阈值])

== 每次取样要用三项成本
[K2] 在每个方向上选取一族跟随平滑方向场的长条区域，称为长窗。同向长窗内部不交。短窗可以在必要处重新起始。每个长窗的截面有一个有向角加权平均值。取绝对值并局部线性插值得 $P_i$，扣除非负容差 $f_i$ 后记 $V_i=(P_i-f_i)_+$。在外框远处剖面为零。

用 $"TV"$ 表示总变差，即各段函数值变化的绝对值之和对所有分割取上确界。对方向 $q in {v,h}$，把长窗变差按高度 $mu$ 分为两项
$ B_q=U/E sum_i "TV"(min(V_i,mu)), quad T_q=U/E sum_i "TV"((V_i-mu)_+). $
$N_q$ 是短窗回落测度的总量除以 $E$，包括重新起始的端点费用。由 [K2] 的共同估计，两个方向取样用到的六个量满足
#boxnote[$ underbrace((B_v+T_h+N_v), "竖线取样")+underbrace((B_h+T_v+N_h),"横线取样") <= 2w+o(1). $
竖线沿纵向累积能量，用 $B_v$ 控制起始角。向左右追踪时，横向长窗控制峰值，竖向短窗控制回落，所以另外两项是 $T_h$ 和 $N_v$。]
#aside[下界里 $o(1)$ 的含义是先选定各档容差，再取充分大的外框，最后让容差趋零。#go(23)[第 23 页]说明怎样使不同方向与区段共用同一组参数。]
#src[源码　#ch("Tube","窗与剖面")　#ch("Totals","六项成本")　#ch("Stage","共同估计")　#sp("ComparisonPairs","固定 M 的选线输入")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[下界　/　主不等式]
= 从单段比较到精确系数 <pg10>
固定一个取样方向，简写三项成本为 $B,T,N$。$p$ 是合格线比例，固定非整数小数部分时取 $p=1$。记 $Q=2delta>0$ 为沿线角平方积分的渐近下界。此页先用附录 A 的两个引理，让常数的来源单独可见。

== 两个引理怎样接起来
*引理 1　选线（#go(18)[第 18–19 页]）。* 设 $p>0$。给定 $a>B/(j p)$，能选出 $m$ 条样本线。每条线有自己的保留高度集 $G$。令 $u$ 为平滑有向角，$z=abs(u)/d$，则
$ 0<=z<=a, quad Q<=integral_G z^2 (dif b)/R+o(1)<=a M_1+o(1), quad M_1=integral_G z (dif b)/R. $

*引理 2　单段比较（#go(20)[第 20–23 页]）。* 每条线向两侧比较，两段共用该线的 $M_1$。对每段 $S$，以 $P_S$、$N_S$ 记分配到本段的峰值和回落成本。对任意 $D>0$，
$ M_1<=a/(2D) P_S + D/16 N_S+o(1), quad sum_S P_S<=T, quad sum_S N_S<=N. $
每条线的左、右两段都要支撑同一个下界 $Q$。于是 $m$ 条线共给出 $2m$ 个下界，而右边各段的成本只计算一次。沿成本收敛的子列，用原符号表示极限，得到
$ 2m Q<=a(a/(2D) T+D/16 N). $

== 先选权重，再选入口上限
若 $T N=0$，令 $D$ 趋零或无穷即得矛盾。若 $B=0$，可固定 $D$ 令 $a$ 趋零，也矛盾。取 $D=sqrt(8a T/N)$，右侧最小值为 $a^("3/2")sqrt(T N/8)$。令 $a$ 下降到 $B/(j p)$，平方后得
#boxnote[$ B^3 T N >= 128 m^2 (j p)^3 delta^2. $
对 $B/3,B/3,B/3,T,N$ 用算术与几何平均不等式，得到
$ B+T+N >= 2A delta^("2/5")(j p/2)^("3/5") m^("2/5"). $]
若 $p=0$，取零界。若 $p>0$ 且总和取等，则 $B/3=T=N$，入口上限趋于
$ a_* = B/(j p)=(24sqrt(2)m delta/(j p))^("2/5"). $

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[下界　/　固定小数部分与最坏代价]
= 哪些结论只用外框两端就够了 <pg11>
设 $sqrt(n)$ 的小数部分趋于 $r_0 in (0,1)$，$delta=1-r_0$，两向都取 $p=1$。先只用沿线反射带来的归零。这样可以把最坏代价的量级与精确常数分开核查。

== 第一层　固定一条线，向两端比较
取 $m=1$，使用#go(19)[第 19 页]选线和 [K2, §5] 原有的 $-5,L+5$ 两个外端，无须在中线截断路径。按 [K2] 的记号取参数 $b=2B/j$，对应本稿的角度上限 $a>b/2=B/j$。两段共用同一组高度，得
$ 4delta<= a sqrt(2a)/8 (T+N), quad a>B/j. $
若 $B=0$ 可令 $a$ 趋于零，矛盾。将 $a$ 降至 $B/j$，再对其可能取值求最小，
$ B+T+N >=min_(a>0) (j a+16sqrt(2)delta a^("−3/2"))=(j/2)^("3/5") F(r_0). $
用#go(9)[第 9 页]的共同上界和#go(3)[第 3 页]的边长换算，得
$ liminf n^("1/5")(s_G (n)-sqrt(n))>= A delta^("2/5") cases((1+2^("3/5"))/2 &G=V, 2^("3/5")& G=H,D_4). $

记 $M_G (N)$ 为 $[N,2N]$ 内可行规模中 $Delta_G (n)$ 的最大值。在 $(ceil(sqrt(N))+r_0)^2$ 附近取 4 的倍数 $n$，则 $n/N->1$。先固定 $r_0$，再令它趋零，结合#go(5)[第 5 页]的上界，有
#boxnote[$ M_G (N)=Theta(N^("−1/5")), quad G=H,D_4. $
其中 $liminf N^("1/5")M_G (N)>=(2^("3/5")-1)A approx 2.668$。仅此已给出最坏额外代价的紧阶。完全平方数上代价为零，故不能改写为逐点同阶。]

== 第二层　加入镜像线，得到精确倍率
用#go(10)[第 10 页]的完整不等式。$V$ 下两方向分别至少贡献 $2alpha delta^("2/5")$ 和 $2beta delta^("2/5")$。$H,D_4$ 下各至少贡献 $4A delta^("2/5")$。两项相加至多 $2w+o(1)$，故固定小数部分的系数与构造一致。沿用上面的取点方法，配合全对称的一致上界，得到
$ lim_(N->infinity) N^("1/5") M_(D_4) (N)=A. $
#src[外端估计　#sp("TestSpan","单段测试")　#sp("TwoSpans","两段相加")　#sp("FiniteEnergy","有限误差")　#sp("AllSpans","参数次序")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:.83em,spacing:1em)
#sub[下界　/　定理 1 的最后一步]
= 刚超过平方数时，哪种构造更好 <pg12>
$d_n->0$ 时，表列规模用面积界和构造即可。现在只剩 $n>k^2$ 且 $sqrt(n)-k->0^+$，其中 $k=floor(sqrt(n))$。设最优边长为 $L=k+r$，$c=r k^("2/5")$。上界保证 $r->0^+$ 且 $w$ 有界。

== 为未达到能量要求的直线预留空隙
沿线真实倾角的平方积分至少为 1 时称该线合格，空隙上倾角为零。两方向合格比例记为 $p_v,p_h$。若 $c->infinity$，由 [K3] 两比例趋于 1。#go(10)[第 10 页]用 $Q=2(1-r)$，即得#go(11)[第 11 页]令 $delta=1$ 的下界。

若 $c$ 有界，取收敛子列，沿用原符号记极限。把横或纵坐标的小数部分小于 $r$ 的区域称为条纹。$Y$ 是条纹外的空隙面积，$sigma E$ 是条纹内预留的空隙。由 [K3, §2] 及#go(23)[第 23 页]，
$ sigma>=c(2-p_h-p_v), quad limsup Y/E<=w-sigma, quad w<=2c. $
#go(10)[第 10 页]对每个方向给出下界。比例小于 $gamma$ 的方向先计零，损失 $O(gamma^("3/5"))$，再令 $gamma$ 趋零。因此
$ w-sigma>=sum_(i in {v,h}) u_i p_i^("3/5"), quad (u_v,u_h)=cases((2A,2A)&H " 或 " D_4,(alpha,beta)&V). $
若 $c<min(u_v,u_h)$，由 $p_i^("3/5")>=p_i$ 得
$ 0>=w-2c>=sum_i(u_i p_i^("3/5")-c p_i)>=sum_i (u_i-c)p_i. $
故两比例为零，$sigma=w=2c$，$Y/E->0$。但 $k r^3->0$ 且 $n>k^2$，由 [K3] 条纹外下界 $r^("3/2")Y>=eta>0$，与 $r^("3/2")E=O(1)$ 矛盾。故 $c>=min(u_v,u_h)$。每项 $c(1-p_i)+u_i p_i^("3/5")>=min(c,u_i)$，于是 $w>=sum_i min(c,u_i)$。

== 两个分支在哪里相交
双中线给出 $w>=4A$。单竖轴令 $nu=lim nu_n$，则 $2c-nu=w$，归一化边长修正为 $c-nu/2$。
#grid(columns:(0.97fr,1fr),gutter:14pt,align:horizon,[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"220\" height=\"116\" viewBox=\"0 0 220 116\"><path d=\"M37 10V92H215\" fill=\"none\" stroke=\"#527585\" stroke-width=\"1\"/><path d=\"M37 33H205 M121 33V92 M37 76H210\" fill=\"none\" stroke=\"#a1b2bc\" stroke-dasharray=\"3 3\"/><path d=\"M37 76L121 33H205\" fill=\"none\" stroke=\"#076f67\" stroke-linejoin=\"round\" stroke-width=\"2.5\"/><circle cx=\"121\" cy=\"33\" r=\"3.2\" fill=\"#6a419c\"/><circle cx=\"37\" cy=\"76\" r=\"2.6\" fill=\"#076f67\"/><text x=\"34\" y=\"107\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">0</text><text x=\"121\" y=\"107\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#6a419c\">β − α</text><text x=\"210\" y=\"107\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">ν</text><text x=\"27\" y=\"80\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">α</text><text x=\"140\" y=\"22\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#076f67\">(α + β)/2</text><text x=\"32\" y=\"11\" text-anchor=\"end\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"\">b</text></svg>"),format:"svg",width:100%)],[#set text(size:10.4pt,fill:muted)
若 $alpha<=c<=beta$，则 $2c-nu>=alpha+c$，得 $c-nu/2>=alpha+nu/2$。

若 $c>=beta$，则 $c-nu/2>=(alpha+beta)/2$。结合#go(6)[第 6 页]的构造，两分支在 $nu=beta-alpha approx 1.015$ 相交。])
#src[来源　#tr("ClearedSlits","预留")　#tr("WrappedEnergy","合格线")　#tr("FullCost","完整窗")　#tr("FullFraction","合格比例")　#lean("TiltScales/OffSlit","条纹外空隙")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[结构　/　定理 2]
= 达到最优首项的排布长什么样 <pg13>
设 $L-floor(L)->r_0 in (0,1)$，写 $delta=1-r_0$、$Q=2delta$。本节考察一列排布，使 $w=W/E$ 趋于相应要求下的最小极限。只需要达到首项，每个有限规模都允许有更好的摆法。

#tbl((1.4fr,1.7fr,1fr,1fr),pad:6pt,
[对称要求],[$w$ 的目标极限],[竖线 $a_v$],[横线 $a_h$],
[普通或 $C_4$],[$2A delta^("2/5")$],[$a_o$],[$a_o$],
[单竖轴 $V$],[$(alpha+beta)delta^("2/5")$],[$2^("2/5") a_o$],[$2^("−2/5") a_o$],
[双中线或 $D_4$],[$4A delta^("2/5")$],[$a_o$],[$a_o$])
表中 $a_o=(12sqrt(2)delta)^("2/5")$。对某一方向，取#go(8)[第 8 页]相应的 $j,m$，记 $a_*=(24sqrt(2)m delta/j)^("2/5")$，即表中的 $a_v$ 或 $a_h$。角度和长度尺度为 $d=L^("−2/5")$、$R=L^("4/5")$。

#boxnote[*定理 2　典型直线。* 在该方向的全宽上均匀抽取一条直线。用 $theta(b)$ 表示沿线位置 $b$ 处真实方块倾角的绝对值，边界和空隙取零。若 $j=2$，可选一个区间。若 $j=4$，可在中线两侧各选一段，互为镜像。记所选区域为 $I$，则依概率
$ integral_0^L (theta(b)-a_* d bold(1)_I (b))^2 dif b -> 0, quad abs(I)/R -> Q/a_*^2. $]

#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"450\" height=\"82\" viewBox=\"0 0 450 82\"><g fill=\"#f2f6f8\"><rect x=\"5\" y=\"6\" width=\"212\" height=\"54\"/><rect x=\"232\" y=\"6\" width=\"212\" height=\"54\"/></g><path d=\"M5 54H217 M232 54H444\" stroke=\"#8a9fae\"/><path d=\"M338 6V60\" stroke=\"#7549a1\" stroke-dasharray=\"4 3\" stroke-width=\"1.2\"/><path d=\"M79 54V14H113V54Z\" stroke=\"#076f67\" fill=\"#c4e7de\" stroke-width=\"1.4\"/><path d=\"M263.3 54V31H314.7V54Z M361.3 54V31H412.7V54Z\" stroke=\"#7549a1\" fill=\"#e4dbf0\" stroke-width=\"1.4\"/><text x=\"111\" y=\"75\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#076f67\">j = 2,  m = 2</text><text x=\"338\" y=\"75\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#7549a1\">j = 4,  m = 1</text><text x=\"96\" y=\"37\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#076f67\">aᵥ</text><text x=\"289\" y=\"46\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#7549a1\">aₕ</text><text x=\"387\" y=\"46\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#7549a1\">aₕ</text></svg>"),format:"svg",width:100%)
#cap[单竖轴的示意图。左为竖线，右为横线。纵轴表示 $theta/d$，横轴为沿线位置，区间宽度已放大。]

*怎样理解“典型”？* 给定任意误差要求，能把上述两项误差同时压到要求以内的直线比例趋于 1。区间随直线变化。定理没有要求所有直线上的区间在同一位置，也没有给出逐点收敛。

#aside[*例子。* 单竖轴下，横线上的两个区间合起来有多长？由定理，它们的总长与竖线上单个区间的长度之比趋于 $(a_v/a_h)^2=2^("8/5") approx 3.03$。横线上的角度较小，需要更长的区间来积累相同的平方积分。]

*为何能数取向？* 表中单竖轴的两个角度不同。再看端部更大的倾角，还会得到两个新的数值。#go(16)[第 16 页]把它们与镜像、近零角合在一起。

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[结构　/　定理 2 的证明　·　第一步]
= 从一条可用的线到几乎所有直线 <pg14>
#go(10)[第 10 页]证明下界时只需存在一条合适的线。要描述典型排布，需要把结论加强到几乎所有直线。关键在于达到最优主项后，每次放宽不等式所留下的差都必须趋于零。

== 两个方向各自都要取等
在固定小数部分下，取 $p=1$ 并计全部长窗。#go(10)[第 10 页]的两方向下界之和已等于#go(9)[第 9 页]的共同上界。因此沿任何成本收敛的子列，两方向均在算术与几何平均不等式处取等，故
$ B->j a_*, quad T,N->j a_* /3. $

== 入口上限不能经常偏低
#go(19)[第 19 页]对每个入口窗给出阈值 $c_i$。若直线的入口 $x$ 属于该窗，记 $c(x)=c_i/d$，缺失处置零。由求和界，均值 $bb(E)c<=B/j+o(1)=a_*+o(1)$。

若有正比例的标签满足 $c(x)<a_*-eta$，$0<eta<a_*$，取 $a=a_*-eta/2$。对这些标签直接使用#go(19)[第 19 页]的逐线比较，必要时把积分上界移给镜像线。取 $D=2sqrt(2a)$，#go(10)[第 10 页]的相加步骤给出
$ 2m Q <= a sqrt(2a)/8 (T+N). $
右侧在 $a=a_*$ 才达到等号，在更小的 $a$ 处严格不足，矛盾。故 $bb(E)(a_*-c)_+->0$。结合均值上界和 $abs(c-a_*)=c-a_*+2(a_*-c)_+$，得 $c->a_*$ 于 $L^1$。
#aside[$a>B/(j p)$ 用来保证低于指定阈值的入口有正比例。这里正比例由反设提供，所以可以用更小的 $a$。]

== 哪些角度贡献了平方积分
除去 $o(L)$ 的宽度后，可取 $a=a_*+o(1)$。再取 $D=2sqrt(2a_*)$。#go(10)[第 10 页]求和时段数固定，每个差值非负至多差 $o(1)$，总差趋零，所以各段各步均趋于等号。由此
$ integral_G z^2 (dif b)/R=Q+o(1), quad integral_G z(a-z)(dif b)/R=o(1). $
在 $z<=a_*-eta$ 上，$z^2<=2a z(a-z)/eta$。高于 $a_*+eta$ 的部分则被上限排除。#go(19)[第 19 页]删掉的能量为 $o(1)$，故 $abs(u)/d$ 按 $u^2 dif b$ 加权后集中在 $a_*$。
#src[依据　#sp("LineEnergy","逐点删减")　#sp("LineMargins","高度筛选")　#sp("PathSample","路径")　#sw("Typical/Intervals","前作的三取向区间命题")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[结构　/　定理 2 的证明　·　第二步]
= 为什么高倾角区域接近一个区间 <pg15>
#set par(leading:.84em,spacing:1em)
记 $l=j/2$，沿用#go(19)[第 19 页]的 $c_i$ 和变差 $v_i$。把一条线看成 $l$ 段，每段的两个端点处剖面都归零。先把#go(14)[第 14 页]的平滑量换回真实角度，再说明每段只够升降一次。

== 从平滑角到真实角度
沿全宽随机竖线取 $p_k=(x,k)$，$-2<=k<=ceil(L)+2$，令 $w_k$ 为正放补全后以 $p_k$ 为心、半径 11 圆盘内的空隙面积。由 Fubini 定理，$bb(E) sum_k w_k <=23 dot.op 22 W/L=O(d)$。线上的空隙长度期望也为 $O(d)$。故以趋于一的概率，两者都不超过 $X^(-9)$。

对每个 $p_k$，在半径 1 内找一块砖，首块为外补正放块。相邻两块都碰到以 $p_k$ 为心的半径 4 圆盘。[K2] 的向量局部估计说，凡碰到该盘的砖，其截断向量与 $p_k$ 处的平滑向量相差至多 $C w_k$。逐项相加，再对线上的任意点取下邻整数，得到所有相交砖的截断向量模长及 $g$ 均为 $O(X^(-9))$。因截断模长是 $min(theta,X^(-2))$，可恢复真实角度。对线上各点再次用局部估计，半径 10 所需的空隙被相应的 $w_k$ 控制。空隙处用长度界，故
$ integral_0^L (abs(g-theta)+abs(abs(u)-theta)) dif b =O(X^(-9)). $
外补区域的短延伸同理，水平线交换坐标即可。

== 每段只够一次升降
以 $x$ 的入口窗为 $i$。因 $sum U f_i<=C xi W$，有 $f_i/d -> 0$ 依概率成立。#go(14)[第 14 页]给出 $c_i/d -> a_*$。若 $l=1$，则 $v_i/d -> 2a_*$。若 $l=2$，两个半段变差除以 $d$ 的较小者趋于 $2a_*$，两者之和的期望至多 $B+o(1)->4a_*$，故差值趋零。这里可先截断较小者取期望下界。因 $mu/d->infinity$，每段都未触及上截断，且 $sup P_i/d<=a_*+o(1)$。

由#go(19)[第 19 页]直线误差的均值 $O(X^6)$，典型线上 $integral abs(P_i-g)<=X^7$。乘以一致上界 $O(X^(-9))$，得 $integral (P_i-theta)^2+integral (P_i-abs(u))^2=o(1)$。故 $P_i^2$ 也集中在 $P_i/d$ 接近 $a_*$ 的部分。具体地，当 $P_i/d$ 和 $abs(u)/d$ 距 $a_*$ 分别超过 $eta$ 与不超过 $eta/2$ 时，$P_i^2<=C_eta (P_i-abs(u))^2$。其余异常部分用#go(14)[第 14 页]的能量集中。由真实角度的对称性，每段内 $integral P_i^2=Q/l+o(1)$。

#boxnote[在每段取 $P_i/d>=a_*-eta$ 的点集在框内的区间包络。包络外能量趋零。若内部某处 $V_i/d=v$，由两端归零，变差除以 $d$ 至少为 $4(a_*-eta-f_i/d)-2v$。所以包络内 $P_i/d>=a_*-2eta-o(1)$。令 $eta$ 缓慢趋零，包络内 $P_i/d=a_*+o(1)$，长度为 $(Q/(l a_*^2)+o(1))R$，从而得到#go(13)[第 13 页]的平方误差界。两段时可将一侧区间直接反射到另一侧，因为 $theta$ 对称。]
#src[依据　#sw("VectorField","局部估计，第 76–81 行")　#sp("TwoApproximations","直线误差")　#sw("Typical/Intervals","三取向情形")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[结构　/　定理 2 的推论]
= 单中线对称至少需要九种取向 <pg16>
#set par(leading:.8em,spacing:.94em)
沿用#go(13)[第 13 页]的条件，假定排布达到最优首项。取向按模 $pi/2$ 计数，保留正负号。下表每个中心各取半径为相应尺度乘以小常数 $eta$ 的邻域。单竖轴时 $a_v!=a_h$，且 $e/d=X^6$，故九个邻域互不相交。
#tbl((1fr,2.3fr,.7fr,1.4fr),pad:4.5pt,
[尺度],[邻域中心],[群数],[每群至少有],
[近零（$d$）],[$0$],[1],[$(1-o(1))L^2$],
[$d$],[$plus.minus a_v d, quad plus.minus a_h d$],[4],[$Omega_eta (L^("9/5"))$],
[$e$],[$plus.minus sqrt(2a_v)e, quad plus.minus sqrt(2a_h)e$],[4],[$Omega_eta (L^("6/5"))$])
由#go(15)[第 15 页]，在 $abs(theta/d-a_*)<eta$ 内至少有 $(Q/a_*^2-o(1))L R$ 块。只需对典型线在区间内满足条件的长度积分，每块面积为 1。又因典型线上 $theta>=eta d$ 的长度为 $O_eta (R)=o(L)$，故 $theta<eta d$ 的块占比趋于 1。 反射使非零的正负两群等大。

== 为什么还有四群更大的倾角
取 $D=2sqrt(2a_*)$。#go(10)[第 10 页]取等，#go(22)[第 22 页]保留的两处差值都必须趋零。因此在同一方向的全部比较段上，
$ sum_S J_S -> N/2>0, quad sum_S integral (D/8-f_D (g_2/e))dif J_S ->0. $
函数 $f_D$ 仅在 $D/2$ 取最大值，离开任意固定邻域损失有正下界。故 $J_S$ 的总量集中在 $g_2/e$ 接近 $sqrt(2a_*)$ 的点上。

取 $0<eta<sqrt(2a_*)/2$，记满足 $abs(theta/e-sqrt(2a_*))<eta$ 的真实方块数为 $n_eta$。在 $g/e$ 的半径 $eta/2$ 邻域内，除去这些块，剩余面积为 $O_eta (W/e)$。事实上空隙只有 $W$，其余点的平滑向量与所在砖的截断向量至少相差 $eta e/2$，含外补正放块也是如此。对局部估计积分并用 Fubini 定理即可。因路径推前密度至多 $1+4H_0$，较小邻域每段的跳变质量至多
$ (1+4H_0) H_0/(h E) (n_eta+O_eta (X^24)), quad H_0/(h E)=(B_0/lambda) X^(-36). $
若有子列 $n_eta=o(X^36)$，在#go(23)[第 23 页]每级参数固定后再取足够大的 $X$，使上式趋零，矛盾。故 $n_eta=Omega_eta (L^("6/5"))$。

#aside[*下界。* 八种取向至少漏掉 $Omega_eta (L^("6/5"))$ 块。若限用八种仍有相同的 $W/E$ 下极限，取趋近它的子列就会矛盾。故下极限严格增大，增量常数未知。双中线或全对称的两方向重合，同理至少五种。]

*构造端。* #go(6)[第 6 页]单镜轴双方向构造只用两种带参数。每个参数 $t$ 在 [K1, §2] 对应斜率 $0,-t,s,s-t$，$s=sqrt(2t-t^2)/(1-t)$。计入镜像、转角和正放块，至多 $1+2 dot.op 3 dot.op 2=13$ 种。九到十三之间的精确最小值尚未确定。
#src[依据　#sp("JointSlab","路径推前")　#sw("VectorField","向量局部误差")　#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","四取向构造")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set par(leading:1.02em,spacing:1.29em)
#sub[应用　/　推论]
= 哪些对称仍有可能出现在最优解里 <pg17>
== 坐标镜轴在几乎所有规模上消失
由#go(11)[第 11 页]，单中线的系数严格大于普通系数。紧致性使差距在 $r_0 in [eta,1-eta]$ 上一致为正。每个 $[k^2,(k+1)^2)$ 中被排除的整数至多 $4eta k+O(1)$ 个。求和再令 $eta$ 趋零，得到自然密度一的规模集合，其上普通最优排布没有坐标镜轴。此论证不排除对角镜轴。

== 只要求某种非平凡对称
把#go(4)[第 4 页]的单象限构造用于整个框，可保留一条对角镜轴和普通首项。按#go(5)[第 5 页]用 $A$ 代替 $2A$ 反演，若达到整数边长则直接用网格。两种情形都先删至多一个对角线固定块调整奇偶，再删二元轨道。因此若只要求存在某种非平凡对称，所有规模的代价都是 $o(n^("−1/5"))$。#go(7)[第 7 页]给出四重旋转的相似结论。首项相同仍可能有更低阶的损失，因而尚不能断言最优解最终没有任何非平凡对称性。

== 随机取一个可全对称装填的规模
从 $1<=n<=N$ 且 $n equiv 0,1 (mod 4)$ 的整数中均匀选取。每行 $k^2<n<=(k+1)^2$ 内，$d_n$ 落在固定区间 $[u,v] subset.eq [0,1]$ 的可行整数有 $k(v-u)+O(1)$ 个。求和后，$d_n$ 趋于均匀分布。由#go(2)[第 2 页]，$Z=n^("1/5") Delta_(D_4) (n)$ 满足
$ lim_(N -> infinity) Pr(Z<=x)=(x/A)^("5/2") quad (0<=x<=A), quad lim_(N->infinity) bb(E) Z=5 A/7. $
均值只用到一致有界性。计算分布时可以先删去两端任意小的固定比例，因此这项结论也无需临界区下界。

== 把同一份排布复制成 $q times q$ 份会怎样
复制一份最优排布得到的边长为 $q s(m)$。本段只用 [K3] 的普通边长公式。取 $g(m)=s(m)-sqrt(m)$。对每个固定 $eta>0$，在 $d_m>=eta$ 上，同时对所有整数 $q>=2$ 有
$ g(q^2 m)/(q g(m)) <= q^("−7/5") (d_(q^2m)/d_m)^("2/5")+o_eta (1)<=1/q+o_eta (1). $
因为 $q ceil(sqrt(m))$ 是整数，故 $d_(q^2m)<=q d_m$。余项的一致性来自 $q^2 m>=m$ 和分母中 $d_m$ 的正下界。因此除一个自然密度为零的集合外，所有倍数同时满足 $s(q^2 m)<q s(m)$。结论仍允许无穷多个例外。

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 A.1　/　引理 1 的准备]
= 为什么插值后中点仍然归零 <pg18>
#set par(leading:.79em,spacing:.94em)
令 $b_c=L/2$。本页取沿窗方向为 $b$，横向暂记为 $a$，假设排布关于 $b=b_c$ 反射不变。要证在后面实际用到的长窗上，$P_i (b_c)=0$。证明不能只看原始角度，因为 [K2] 为避免接触的重复计数，在部分区间内改写了剖面。

== 对称化平滑核
本页以 $phi$ 表示模 $pi/2$ 选出的有向角，以 $omega=X^(-2)$ 表示截断阈值。[K2] 在小角支 $abs(phi)<=pi/8$ 用向量 $(max(-omega,min(phi,omega)),0)$，在另一支用
$ (omega sin(4phi), -omega cos(4phi)). $
反射使第一分量变号，第二分量保持，包括 $45 degree$ 的歧义点。空隙和正放块的向量均为零，故框外的正放补全不影响此性质。

取 [K2] 的四分之一转不变平滑核 $K_0$，再与它关于一条坐标轴的反射取平均。所得核仍光滑、非负、积分为一，支撑半径不超过 $1/200$，保留转动不变性与所需的固定导数界。这一步在原核定义处作替换，保留 #lean("SharpWaste/TurnKernel","TurnKernel") 输出的全部核性质。卷积后的第一分量 $u$在整条轴上为零，模长 $g$ 满足 $g(a,b)=g(a,L-b)$。因此无论长窗的壁是否对称，其在 $b_c$ 的有向平均都为零。

#proof[*扇区估计。* #go(20)[第 20 页]的保留路径在中线上不可能碰到 $45 degree$ 的方块。在该块内任一点，沿两个局部坐标各选距边较远的一侧，可在块内放进以此点为顶点、半径 $1/200$ 的四分之一圆盘。平滑核的四分之一转对称性保证这个扇区承载 $1/4$ 的质量。向量的第二分量处处非负，在该块恰等于 $omega$。故此点 $g>=omega/4$，与路径上 $g=O(e)$ 及 $omega>=X^(-2)$ 矛盾。]

== 排除跨过中线的插值
若发生插值，则存在中心 $c$ 满足 $abs(c-b_c)<=1/8$。按 [K2] 的错排接触条件，有两块 $i,j$，中心为 $(a_i,b_i),(a_j,b_j)$，满足
$ c=(b_i+b_j)/2, quad rho<=a_j-a_i<=1-rho, quad 3/4<=abs(b_i-b_j)<=5/4. $
其中 $0<rho<=1/10$。从 $i$ 出发向右和从 $j$ 向左的延续序列都至少走一步，因为终点要到达另一块或更远。两方向的倾角总和分别至多 $rho/2$，故两块各自倾角都不超过 $rho/2$。
在 $abs(b-b_c)<=3/4$ 的带内，外补中心分布于两侧。同侧的外补中心横差为整数，异侧横差至少 $L+1$，内外两中心的横差至少 1。由 $rho<=a_j-a_i<=1-rho$ 知两块都在原框内。这里用的是补全网格的坐标，无须假定整个补全具有镜像对称性。

把 $i$ 关于 $b=b_c$ 反射得到 $i'$。它与 $j$ 横坐标不同，横差至多 $1-rho$，纵差仅为 $2 abs(c-b_c)<=1/4$。两块各含同心正放方块，边长至少 $1/(cos phi+abs(sin phi))>=1-rho/2$。两个内方块内部相交，矛盾。故没有插值抹去中线的零点。
#src[核对　#sw("TurnKernel","核")　#sw("VectorCap","向量")　#srcg("RealExteriorGrid","外补中心")　#ch("Tube","插值剖面")　#ch("Persistence","错排接触")　#ch("Run","角度和")　#sp("LowCells","低变差")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 A.2　/　引理 1 的证明]
= 哪些线能用，能选到多少条 <pg19>
#set text(size:11.7pt)
#set par(leading:.8em,spacing:.93em)
#aside[*逐线条件。* 固定 $a>gamma>0$。除去下列例外，合格且满足 $c_i/d<=a-gamma$ 的入口都可用。$a>B/(j p)$ 保证小 $gamma$ 时能选到。#go(14)[第 14 页]反设有正比例的入口满足阈值，只需逐线条件。]

== 两个半段只需较小的变差
令 $v_i$ 为 $min(V_i,mu)$ 的总变差，$v_i^-,v_i^+$ 为中线两侧的变差。按#go(8)[第 8 页]取 $j$，定义
$ c_i=f_i+cases(v_i/2 & j=2, min(v_i^-,v_i^+)/2 & j=4) <= f_i+v_i/j. $
若 $c_i<mu$，在全段（$j=2$）或变差较小的半段（$j=4$）有 $P_i<=c_i$。因为两端归零（#go(18)[第 18 页]），到达截断高度再返回至少需要 $2mu$ 的变差。对窗内各标签 $x$，由全段上界或 $g$ 的镜像对称性，
$ integral_(-2)^(L+2) (g(x,b)-c_i)_+ dif b <=2 integral_(-2)^(L+2) abs(g(x,b)-P_i (b)) dif b. $
这里无须假设插值后的 $P_i$ 对称。

== 低于阈值的入口有多少
取 $0<gamma<1$，$p>=gamma$，$a'=B/(j p)+gamma$，$a=a'+gamma$。因 $B<=2M+1$，最终 $a'd<mu$。求和只计含合格且未排除入口的窗，固定小数部分时计全部。由 $sum U f_i<=C xi W$，
$ sum U c_i <= E B/j+C xi W, quad p-B/(j a')=p gamma/a'>=gamma^3/(2M+2). $
由 $d L=E$，剔除 $c_i>a'd$ 后仍有至少 $p-B/(j a')-O(xi M/a')$ 的宽度比例。直线误差总量为 $O((U+1)W+W^2)=O(X^36)$，所以超额积分大于 $tau X^12$ 的标签只占 $O(X^24/tau)=o(L)$。

*转给镜像线。* 合并入口覆盖、正则性、小角矩、能量、两符号起点相位、终点剖面和局部空隙的例外，另删中线附近宽 4 的带。需要镜像线时加上坏集的反射，宽度至多加倍。各项均先限定在剩余宽度的小部分内。由 $g(L-x,b)=g(x,b)$，超额积分界可由 $x$ 转给 $L-x$，不要求镜像窗有相同的 $c_i$ 或预留集对称。

== 同一条线共用一组高度
先定 $T_0$，限制 $abs(u)<=T_0 d$，再取小 $tau$。由 $a-a'=gamma$，删去 $g>a d$ 至多损失 $T_0^2 tau/gamma$ 的角平方积分。两符号相位排除长至多 $X^21$ 的高度，另留 $X^23/2$ 处理坏高度和端部。对 $b,b+h,b-h$ 共同排除不安全路径，再删去两档平坦性的例外及平移，后者花费 $O(T_0^2/X)$。参数次序见#go(23)[第 23 页]。

保留集 $G$ 满足 $abs(G)<=C_G R$。固定小数部分时先取 $r_0<b_0<min(2r_0,1)$ 得 $Q=2(1-b_0)$，再令 $b_0$ 降至 $r_0$。临界区取 $Q=2(1-r)$。由 $d^2 R=1$ 和 $z=abs(u)/d<=a$，
$ Q<= integral_G z^2 (dif b)/R+o(1)<=a M_1+o(1), quad M_1=integral_G z (dif b)/R. $
#src[改写　#sp("CappedLabel","标签")　#sp("SelectLine","选线")　#sp("RatioLimits","相位例外")　#sp("LineEnergy","删减")　#sp("CappedPairs","终点")　#sp("PathSample","三起点")　#sp("ComparisonPairs","共同筛选")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set text(size:12pt)
#sub[附录 A.3　/　引理 2 的证明　·　峰值]
= 内侧比较为什么能在镜轴停下 <pg20>
用 $j$ 表示沿线归零给出的系数。另用 $m$ 表示样本线数，取值 1 或 2。若有横向镜像，可以选两条线 $x_-<L/2<x_+$，只需将各自的内侧比较停在中线。在本节中以 $x_c=L/2$ 表示中线坐标。
#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 440 54\" width=\"440\" height=\"54\"><rect x=\"2\" y=\"3\" width=\"436\" height=\"48\" fill=\"#f4f8f9\" stroke=\"#18374b\" stroke-width=\"0.8\"/><path d=\"M101 3 L101 51\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"3 2\"/><path d=\"M101 18 c -33.949999999999996 -9 -58.199999999999996 8 -97 -2\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"4,16 10,13 10,19\" fill=\"#087d72\"/><path d=\"M101 18 c 40.949999999999996 -9 70.2 8 117 3\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"218,21 212,18 212,24\" fill=\"#087d72\"/><circle cx=\"101\" cy=\"18\" r=\"2.6\" fill=\"#087d72\"/><path d=\"M101 36 c -33.949999999999996 -9 -58.199999999999996 8 -97 -2\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"4,34 10,31 10,37\" fill=\"#7549a1\"/><path d=\"M101 36 c 40.949999999999996 -9 70.2 8 117 3\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"218,39 212,36 212,42\" fill=\"#7549a1\"/><circle cx=\"101\" cy=\"36\" r=\"2.6\" fill=\"#7549a1\"/><path d=\"M339 3 L339 51\" stroke=\"#7549a1\" stroke-width=\"1.6\" stroke-dasharray=\"3 2\"/><path d=\"M339 18 c -41 6 -70 -7 -117 -2\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"222,16 228,13 228,19\" fill=\"#087d72\"/><path d=\"M339 18 c 34 6 58 -7 97 3\" fill=\"none\" stroke=\"#087d72\" stroke-width=\"1.4\"/><polygon points=\"436,21 430,18 430,24\" fill=\"#087d72\"/><circle cx=\"339\" cy=\"18\" r=\"2.6\" fill=\"#087d72\"/><path d=\"M339 36 c -41 6 -70 -7 -117 -2\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"222,34 228,31 228,37\" fill=\"#7549a1\"/><path d=\"M339 36 c 34 6 58 -7 97 3\" fill=\"none\" stroke=\"#7549a1\" stroke-width=\"1.4\"/><polygon points=\"436,39 430,36 430,42\" fill=\"#7549a1\"/><circle cx=\"339\" cy=\"36\" r=\"2.6\" fill=\"#7549a1\"/><path d=\"M220 1 L220 53\" stroke=\"#18374b\" stroke-width=\"1.8\" /></svg>"),format:"svg",width:100%)
#cap[两条紫色虚线为所选竖线。各区段内两条轨迹构成一对，箭头指向该区段的远端。]
两条线各有一对外、内区段。每段取从样本线至远端的闭区间 $S$，内部不交。取 $m=1$ 时则只比较两个原外端 $-5,L+5$。令 $H_0=B_0 e$ 为路径角上限，$h=lambda/d$，$C=lambda a<=1/8$，$D>0$ 为自由参数。在每个区段内按 [K2] 的规则从保留高度 $b$ 和 $b plus.minus h$ 同时出发。

== 相位允许半个周期
记 $chi(t)=exp(2pi "i" t)$。中线端原始相位使用开块指示函数。点若落在开块内，该块被反射固定，取向只能为正放或 $45 degree$。后者已由#go(18)[第 18 页]排除。正放块中心在轴上，相位相差半个周期。若未落在开块内，指示函数为零，相位就是 $chi(x_c)$。故两条路径的端相位均在 $plus.minus chi(x_c)$ 中。

两路径的出发高度为 $b$ 和 $b plus.minus h$，平移符号按原相位比较选取，取决于方向和 $u$ 的符号。$g_1,g_2$ 分别沿两条路径取值。设 $D_S=integral_S (sec g_2-sec g_1)$，不论向左或向右均按正长度积分。令 $q=lambda z$。任意终点的路径误差各为 $2H_0$，起点误差为 $X^(-2)$。把两个符号吸收为各自的半整数平移，用圆弦界得
$ "dist"(D_S-q,1/2 ZZ)<=epsilon_X=(4H_0+X^(-2))/4. $
若 $abs(D_S)>1/4$，则 $4C abs(D_S)>=q$。否则 $D_S-q in [-3/8,1/4]$，最近半整数若为 $-1/2$，有 $epsilon_X>=1/8>=q$，其余取零。结合 $abs(sec g_2-sec g_1)<=2H_0 abs(g_2-g_1)$，得
$ q <= integral_S (sec g_2-sec g_1)_+ + epsilon_X + 8C H_0 integral_S abs(g_2-g_1). $

== 峰值只计本段
令 $w_i=(V_i-mu)_+$，$P_S=(U/E)sum_i "TV"_S (w_i)$，对第二路径入口窗 $i=i(b)$ 令 $b_p=(mu+f_i+1/2 "TV"_S (w_i))/e$。样本端已排除超限例外，且 $abs(u)<=T_0 d<=mu/2$，由 #sp("EndCap","end_cap") 有 $V_i<=mu$。远端由#go(18)[第 18 页]或框外补全归零，故 $w_i$ 两端为零，$P_i<=e b_p$。在端点以外不要求路径或窗互为镜像。入口标签推前密度至多 $1+H_0$。每窗宽 $U$，故
$ integral_G b_p (dif b)/R<=C_G mu/e+(1+H_0)(P_S/2+O(xi M)). $
#src[来源　#sp("PairPhase","任意终点")　#sp("PhaseLines","起点")　#sp("EndCap","端点")　#sp("LaunchMap","标签")　#sp("PeakIntegral","峰值")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 A.4　/　引理 2 的证明　·　回落]
= 只计算跨过阈值的跳变 <pg21>
#set par(leading:.84em,spacing:1em)
沿第二条路径出现的高角度，可以用短窗的回落量控制。为了在#go(10)[第 10 页]把各段相加，必须先明确这笔成本属于哪一段。

== 先定义物理测度，再限制开条带
#go(23)[第 23 页]说明怎样同时确定所有短窗的时间变差测度 $nu_i$。保留每个短窗原始两端的跳变费用。将 $nu_i$ 限制于原工作时间的左开右闭区间，加原端点原子，与横向长度测度取乘积，限制于移动窗内再推至物理平面。沿竖向短窗求和得 $cal(N)_v$。对于竖直取样，
$ N_S=frac(cal(N)_v ({(x,y): x in S^"∘"}),E), quad sum_S N_S <= N_v, quad sum_S P_S<=T_h. $
开条带不交，闭区间变差可加。即使边界有质量，所需不等式仍成立。在中线不重启短窗。按 #tr("TrimReturn","修剪回落证明") 从选门处改用本页的门，低侧不增，高侧比较余量变为 $max(s_0,0)+mu$。

== 把跳变限制在两条路径明显分离的部分
令 $t_0=lambda e$，$Delta g=abs(g_2-g_1)$。以下积分域均为 $G times S$，使用高度与沿程长度的乘积测度。设 $I_1=integral Delta g$，$I_2=integral bold(1)_(g_1>=t_0,g_2>=2t_0)Delta g$，$I_3=integral abs(g_2-P_(i(b)))$。定义
$ dif J_S=1/(h E) bold(1)_(g_1<t_0,g_2>=2t_0) Delta g dif b dif x. $
以 $J_S$ 兼记总量。在该集合上 $Delta g>=t_0$，从而 $lambda^2 e<=lambda Delta g$。若只要求 $g_2>g_1$，两者可无限接近，固定的比较误差就无法被跳变吸收。

== 在原路径上重选门函数
对 $S=[l,r']$，$r'-l>=2$，取 $chi_S (x)=max(0,min(1,x-l,r'-x))$。它在开区间外为零，总变差为 2。去掉两端各宽 5 的带 $Z_S$ 后，门值为 1，剩余部分在框内。即使两带重叠，合并长度仍至多 10。

沿用两种符号的掩码，其和不超过 1。对本段的新门应用允许任意开区间的回落密度估计，得密度 $F_S$。在内段，伙伴点 $y_2$ 仍在框内，继承原平坦性及位移误差界 $2h/X$。按#go(23)[第 23 页]参数，跳变处 $3alpha_0 e<=2t_0<=g_2<=H_0<=b_* e$。故由 [K2] 的逐点比较，
$ 2bold(1)_(g_1<t_0,g_2>=2t_0)Delta g<=F_S (y_2)+2lambda Delta g+2H_0 bold(1)_(Z_S). $
用面积推前界 $1+4H_0$ 和 $I_1<=C_1 h W$，原速率与端点误差各为 $O_lambda (X^(-1))$，所以
$ 2J_S <= (1+4H_0)(N_S+O_lambda (X^(-1)))+2C_1 lambda M+ (20H_0 abs(G))/(h E). $
#boxnote[末项为 $O_lambda (X^(-12))$。按#go(23)[第 23 页]的次序压低误差，便有 $2J_S<=N_S+o(1)$。这个因子 2 将决定#go(22)[第 22 页]的回落系数。]
#src[来源　#sp("SpanEdges","端带")　#sp("DensityBudget","密度")　#sp("JumpPoint","逐点比较")　#sp("JumpIntegral","积分")　#sp("Weighted","加权")　#sp("ScaledCharges","归一化")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 A.5　/　引理 2 的证明　·　合并]
= 峰值和回落怎样共同控制一阶积分 <pg22>
目标是控制 $M_1=integral_G z (dif b)/R$。#go(20)[第 20 页]给出峰值 $b_p$ 的平均上界，#go(21)[第 21 页]控制跳变测度 $J_S$。用一个可调的权重把同一个 $z$ 分成两部分。

== 先保留有限误差
取 $psi=(1-b_p/D)_+$，$f_D (y)=y(1-y/D)_+/2$。将#go(20)[第 20 页]的 $q$ 估计乘 $psi$，利用 $z<=a b_p/D+psi z$。正割正差至多 $((g_1+g_2)/2+2H_0^3)Delta g$。当 $g_2<2t_0$ 时线性系数至多 $2t_0$，两角都大的部分交给 $I_2$。跳变部分置 $y=g_2/e$，按 $y<=D$ 与 $y>D$ 分别有 $y psi<=2f_D (y)+(y-b_p)_+$。由 $e(y-b_p)_+<=abs(g_2-P_(i(b)))$ 及 $h e E=lambda R$ 得
#boxnote[$ M_1 <= a/D integral_G b_p (dif b)/R + integral (f_D (g_2/e)+lambda/2)dif J_S + cal(E)_S, $
$ cal(E)_S=(epsilon_X abs(G)+(8C H_0+2t_0+2H_0^3)I_1+H_0 (I_2+I_3))/(lambda R). $]
#proof[*归一化核算。* 跳变处有 $g_1<t_0$，故 $psi (g_1+g_2)/2<=lambda e/2+e f_D (y)+(g_2-e b_p)_+/2$。最后一项乘 $Delta g<=H_0$ 后由 $H_0 I_3$ 支付。首两项乘 $Delta g$，除以 $lambda R=h e E$，恰得到上式的 $J_S$ 项。为使用正割估计，$g_2<=g_1$ 时直接把正差置零。]

== 哪些误差可以共用原来的上界
三个非负误差积分都可以用原大区段的上界。取分离配对精度 $lambda^2$，两边际由原推前界控制。#go(21)[第 21 页]的新段保持原路径和配对，因此
$ I_1=O(h W), quad I_2=O(lambda^2 W/e^2), quad I_3=O((U+1)W). $
从 $e R=E$、$h e E=lambda R$ 得 $cal(E)_S=O(lambda+X^(-12)+(X^(-2)+X^(-10))/lambda)$，端带项为 $O_lambda (X^(-12))$。这里 $O(lambda)$ 的常数只依赖先于 $lambda$ 选定的量。

#boxnote[*主项只用本段成本。* 代入#go(20)[第 20 页]的峰值上界，再用 $f_D (y)<=D/8$ 和#go(21)[第 21 页]的 $2J_S<=N_S+o(1)$，依次得到
$ M_1 &<=a/(2D) P_S+integral f_D (g_2/e) dif J_S+o(1) \
 &<=a/(2D) P_S+D/16 N_S+o(1). $]
在 $y>=0$ 上，$f_D$ 仅在 $y=D/2$ 达到 $D/8$。保留第一行才能在#go(16)[第 16 页]从等号条件反推倾角。至此证明了#go(10)[第 10 页]的引理 2，参数的选取次序列在下一页。
#src[误差　#sp("PairAngle","角差")　#sp("JointSlab","分离配对")　#sp("PartnerError","剖面误差")　#sp("ScaledCharges","有限费用")　#sp("PathEnergy","相位积分")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 A.6　/　共同成本与极限]
= 如何在同一列排布上选取参数 <pg23>
#go(9)[第 9 页]和#go(12)[第 12 页]分别使用了无预留和有预留的成本上界。两处都必须先固定窗和测度，再选线和比较方向。否则同一笔空隙可能重复计入几个区段。

== 构窗和修剪在全框只做一次
沿用 [K3] 的构窗，把短窗比较剖面限幅后扣 $mu$ 取正部，长窗不变。#tr("ContactBudget","contact_budget") 先给同一组时间变差测度 $nu_i$（见#go(21)[第 21 页]） 和全六项上界 $2M+epsilon$，再对任一合法预留集和完整窗选择给出接触估计。高变差计全部长窗。低变差只计有合格且未排除入口的长窗，也可在无预留时计全部。

*无预留。* 取空集和全部长窗，接触成本至多 $2W$，故两方向三项实际成本之和至多 $2w+o(1)$，$w=W/E$。*有预留。* 仅在 $r->0^+$ 且 $c=r k^("2/5")$ 有界时使用。按 [K3, §2] 在周期条纹中先固定安全的空隙预留集，面积 $sigma E$，并取例外标签集。按原例外集确定完整窗，另删其镜像只影响选线。将 #tr("AngularBoard","AngularBoard 第 104–111 行") 的实际缩减成本直接代入 #tr("Joint","joint")，若 $u_0>0$ 是预先固定的接触宽度下界，得到
$ sum_(i in {h,v})(B_i+T_i+N_i)<=2(w-sigma)+8(r/u_0)w+epsilon. $
这里使用同一组窗，可以在原证明调用全宽测试之前停下。固定参数再让 $r->0$ 即可。

== 从允许误差到外框尺度
*先定误差。* 固定 $M,gamma$、误差及各项坏宽度，取正则性和小角参数、$T_0,C_G,B_0$，再取小 $lambda$ 使 $lambda a<=1/8$，按 $lambda^2$ 定分离精度。

*再构造窗。* 取大整数 $b_*>=max(10,B_0)$，批参数 $b_*^3$，接触精度 $1/b_*$，$xi=b_*^(-4)$，满足 $4xi<=lambda^2/16$。定接触宽度后按 $lambda/2$ 取回落平坦性参数 $alpha_0$，使 $3alpha_0<=2lambda$、$max(s_0,0)<=lambda^2 e/4$。另取分离配对所需的平坦性精度 $lambda/3$。

*最后放大外框。* 定好覆盖常数后，取 $X>=2/lambda^2$ 足够大，截断角 $X^(-2)$，此时 $mu<=lambda^2 e/2$。同一构窗适用于固定紧区间内所有 $a,D>0$，逐级扩大区间、缩小误差并取对角子列。
#proof[*同一列排布上同时取极限。* 第 $s$ 级先把总坏宽度控制在 $L/s$ 内，必要时为镜像加倍预留。对 $a,D in [2/s,s]$，用 $1/s$ 网格选较低一级的入口阈值，给上限留 $1/s$。所有涉及 $a,D$ 的有限误差都用该区间上的最大系数，尤其使 $T_0^2 tau s$ 趋零。相位筛选对整个角带和两个符号有效，$D$ 只在最后的代数估计出现。每一级取足够大的 $X$ 后，再让 $s$ 缓慢增大。因而#go(14)[第 14 页]可以先固定同一组成本，再在正比例的标签集内选线。]

#src[来源　#tr("MatchedSpans","两档精度")　#tr("TrimSpan","余量")　#tr("SafeBoard","预留")　#tr("Contacts","接触")　#ch("Physical","物理测度")　#sp("Accounts","分摊")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 B.1　/　双中线的例外规模]
= 偶数平方少一块，中心块正放 <pg24>
#set par(leading:.78em,spacing:.91em)
令 $K=2k$，$n=K^2-1$。双中线反射下，非中心轨道大小是 2 或 4，故恰有一块中心块。穿过任意中线的开块必被相应反射固定，只可能正放或转过 $45 degree$。

#boxnote[*命题 3。* 若只额外规定中心块正放，记最小边长为 $s_(H,0)$，则
$ s_(H,0) (K^2-1)=K+(2A+o(1))K^("−2/5"). $
其余轴上方块仍允许转过 $45 degree$。]

*上界。* 取 $L=K+(2A+epsilon)K^("−2/5")$，则 $K_L=K+1$ 为奇数，$Delta->1$。#go(4)[第 4 页]的构造有中心十字，空隙至多 $(4A+o(1))E$，而 $L^2-n=(4A+2epsilon+o(1))E$。保留中心块，按需删去一对轴上块，使总数模 4 余 3，再删四元轨道。

*下界。* 若下界失败，可居中扩大到 $L=K+r$，$r=c K^("−2/5")$，固定 $0<c<2A$。此时 $W=1+2K r+r^2$，$w->2c$。重复#go(12)[第 12 页]至使用 $n>K^2$ 之前，得 $Y/E->0$，故 $r^("3/2")Y->0$ 且 $r^2W->0$。本附录将在这一假设下导出矛盾。

== 第一步　证明加权角平方和满足 $r S<1$
以下在附录 B 内重新定义 $X,T,U$ 等符号。取充分大的固定 $b$，记 $b_0$ 为前作条纹截断常数。砖 $Q$ 的绝对倾角记 $theta_Q$。置
$ w_Q=1-min(1,((theta_Q-b_0 r)_+-b r)_+/(b r)), quad
A_0=sum_Q theta_Q^2, quad X=sum_Q w_Q theta_Q^2, quad T=A_0-X. $
在左下角坐标下，记砖心两坐标到最近半奇整数的距离为 $d_1,d_2$。在 $X$ 中仅保留 $min(d_1,d_2)>1/10$ 的砖得 $S$，仅保留 $max(d_1,d_2)>=1/20$ 的砖得 $F$。用前作对任意块数成立的原始估计，设 $U=Y+2F+1000002T$，$a=(4b+b_0)r$，有
$ -1+Y/4+r F<=809r S, quad A_0<=40 W+41S+82T, quad T<=C Y^2, $
$ S<=C_b r^2 (U(2U+W)+A_0), quad X<=80(W+D' Y/(b r))+41S, $
$ S<=625 (1+2W+D Y/(2b r)+162 a A_0+C(a+a^2(W+Y/sqrt(r)))(X+W+Y/r)). $
这里 $C,D,D'$ 不依赖 $b$。对 $S$ 的第一个上界由异常块数乘最大支撑角平方得到。

若沿子列 $r S>=1$，则 $Y<=3240r S$、$F<=810S$。若 $T>=S$，由 $S<=C(3240r S)^2$ 得 $r^2 S$ 有正下界。若 $T<S$，则 $U=O(S)$、$A_0=O(W+S)$，因 $S>=1$，同一上界两边除以 $S$ 后同样给出 $r^2(W+S)$ 有正下界。因此 $W=o(S)$，$r T/S=O_b (r^3 Y^2)=o(1)$，$r A_0=o(S)$，$X=O_b (S)$。末式中 $a+a^2(W+Y/sqrt(r))=o(1)$ 且 $X+W+Y/r=O_b (S)$，故 $1<=625 dot.op 3240D/(2b)+o(1)$，矛盾。
#src[定义　#lean("GridThreshold/AxialPacking","格线距离")　#lean("GridThreshold/SlitMargin","远离半整数的坐标")　#lean("GridThreshold/Cells","角权")]

#src[原式　#lean("TiltScales/SignedCutoff","符号与总能量")　#lean("TiltScales/OffSlit","尾项")　#lean("TiltScales/Exceptional","计数")　#lean("TiltScales/Obstruction","合并方式")　#lean("TiltScales/Axial","轴向估计")　#lean("TiltScales/Diagonal","对角估计")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 B.2　/　命题 3 的证明]
= 八条薄条怎样共用一块空隙 <pg25>
#set par(leading:.8em,spacing:.92em)
由#go(24)[第 24 页]，最终 $r S<1$。依次代回得 $Y=O(1)$，$F=O(1/r)$，$T=O(1)$，$U=O(1/r)$，$A_0=O(W+1/r)$，$S=O_b (1+r W)$，所以 $r S=o(1)$。特别地，转过 $45 degree$ 的砖总数有界。

== 第二步　把条纹外的空隙和方块的超额质量合并
在左下角坐标中，取前作的光滑 1 周期函数 $p$，值在 $[0,1]$，距整数不超过 $0.12$ 时为零，至少 $0.20$ 时为一。令 $P=[r,1)^2$ 并作周期延拓。取 $J$ 使单位格积分为一，定义
$ H_0 (x,y)=bold(1)_P (x,y)(1+100r(p(x)+p(y)))/J. $
因 $J=1+O(r)$，它在条纹上为零，在其余处为 $1+O(r)$，每个单位格质量为 1，全框质量 $K^2$。令 $H_1$ 为其在双中线群下的平均，改以框心为原点。此时两坐标上分别偶且 1 周期，条纹为任一坐标距整数不超过 $r/2$。任取固定 $C_0$，记 $e_Q=bold(1)_(theta_Q<=C_0 r)(integral_Q H_1-1)_+$。则
#boxnote[$ Y+sum_Q e_Q <=1+o(1). $]

证明时先用 $H_0$。对前作 #lean("GridThreshold/Cells","localized_cell_balance 第 92–110 行") 取 $v=1-w_Q$、例外集为条纹、下界系数 $1-O(r)$。每格 $integral abs(1-H_0)=O(r)$，振荡因子为 $O(1/(b r))$，来自条纹外局部刚性及截断的利普希茨常数。单位格质量偏差为零，故
$ -1+(1-O(r))Y<=sum_Q w_Q (1-integral_Q H_0)+O(Y/b). $
取 $b>C_0$。所有 $e_Q>0$ 的砖权为 1，且构成群不变集合，故这些砖的 $H_0$ 与 $H_1$ 总质量相同。移项后其余和至多 $809r S$。这是#go(24)[第 24 页]符号估计的逐砖版本，近格线时非正，余者至多 $809 r w_Q theta_Q^2$。先令 $K->infinity$ 再令 $b->infinity$ 即得所断。下文空隙用 $H_1$ 计量，因 $Y=O(1)$，总预算仍至多 $1+o(1)$。

== 第三步　估计每一块在薄条中的质量
每个象限沿两条半轴各取一条宽 $1/2$ 的薄条。先看 $[0,k+r/2] times [0,1/2]$。
设非轴砖在此带有正面积，最低高度为 $u>=0$，令 $s=sin theta_Q$，$c=cos theta_Q$。从下方看 $y=1/2$ 的水平截长 $q$。当 $s>0$，截长先按 $(y-u)/(s c)$ 上升，再保持 $1/c$，此处只看中心以下。正放时直接为 1。

*若 $q<1$，* 由三角形面积公式，带内质量至多 $(1+O(r))q^2/4$。

*若 $q>=1$，* 质量至多 $1/2+e_Q$。当 $theta_Q<=C_0 r$，截长至少为 1 的区间 $[u+s c,u+c+s-s c]$ 包含 $[1/2,1-r/2]$，因为 $c+s-s c=1-(1-c)(1-s)$。周期性和偶性使后者质量至少为 $1/2$，因为单位宽的半周期有质量 $1/2$，最后 $r/2$ 高的条纹为零。若 $theta_Q>C_0 r$，从 $1/2$ 到砖中心截长均至少为 1，带内面积至多 $1/2-(c+s-1)/2$。取足够大的固定 $C_0$ 即可抵消密度的 $O(r)$ 增量。
#src[来源　#ref("papers/one-more-square-above-a-grid.tex","周期密度与条纹刚性，§§1、2")　#lean("GridThreshold/Cells","截断振荡")　#lean("TiltScales/SignedCutoff","逐砖估计，第 121–135 行")]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#sub[附录 B.3　/　命题 3 的证明]
= 每条薄条的缺额至少为 $1/8-o(1)$ <pg26>
#set text(size:11.5pt)
#set par(leading:.76em,spacing:.85em)
一段薄条的缺额定义为空隙质量加上所用的 $e_Q$。记轴上正放砖为 A，$45 degree$ 砖为 D，把壁看作 A。中心块为 A。两条垂直薄条的重叠处已由中心覆盖。重复计算的 $e_Q$ 仅来自框心附近有界多块，每块 $O(r)$。所以四象限八条薄条的缺额之和至多为 $1+o(1)$。

== 半轴上全是正放块
设本正半轴有 $p$ 块非中心轴砖。薄条总质量为 $k/2$，中心占 $1/4$，其余轴砖各占 $1/2$。非轴砖的截长总量至多 $B=k+r/2-p-1/2$。扣除过量后，贡献至多 $floor(B)/2+(1+O(r))(B-floor(B))^2/4$。这是因 $q>=1$ 每块最多贡献 $1/2$，余下截长平方和由凸性在尽量多的 1 和一个余数处最大。故该条缺额至少 $3/16-O(r)$。

== 半轴上出现斜放块
沿本轴从中心到壁，若有 D，至少形成两个 A 与 D 之间的空档。平移及镜像后，每个空档为 $-y<=x<=d_0$，$0<=y<=1/2$，$d_0>=0$。跨轴砖隔开空档，每块非轴砖在薄条内的部分为凸集，故只归属一个空档。每个空档质量为 $d_0/2+1/8+O(r)$，因为整周期部分精确，余下有界区域误差为 $O(r)$。

#grid(columns:(196pt,1fr),gutter:15pt,align:horizon,[#image(bytes("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"230\" height=\"98\" viewBox=\"0 0 230 98\"><path d=\"M5 80H225 M5 35H225\" stroke=\"#9cabb5\" stroke-width=\".8\" stroke-dasharray=\"4 2\"/><path d=\"M5 59.7L48.36 16.36L112 80H5Z\" fill=\"#e4dbf0\" stroke=\"#7549a1\" stroke-width=\"1\"/><path d=\"M164 80V35H225V80Z\" fill=\"#dce9ef\" stroke=\"#34566e\"/><path d=\"M112 80L67 35H164V80Z\" fill=\"#c4e7de\" stroke=\"#076f67\"/><path d=\"M112 80V35\" fill=\"none\" stroke=\"#076f67\" stroke-dasharray=\"2 2\"/><text x=\"43\" y=\"58\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#7549a1\">D</text><text x=\"193\" y=\"60\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">A</text><text x=\"138\" y=\"60\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#076f67\">d₀</text><text x=\"112\" y=\"94\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">0</text><text x=\"164\" y=\"94\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">d₀</text><text x=\"115\" y=\"27\" text-anchor=\"middle\" font-family=\"DejaVu Sans\" font-size=\"10\" fill=\"#18374b\">y = 1/2</text></svg>"),format:"svg",width:100%)],[#set text(size:10.3pt,fill:muted)
*混合空档的形状*　以 D 的右顶点为原点，薄条中绿色部分由宽 $d_0$ 的矩形和两直角边均为 $1/2$ 的三角形组成。只画出轴上两块的一部分。])

设其中有 $m$ 块 $q>=1$，置 $f=d_0+1/2-m>=0$。若 $f>=1/2$，同样用凸性得缺额至少
$ f/2-1/8-(1+O(r))(floor(f)+(f-floor(f))^2)/4 >= 1/16-O(r). $
若 $f<1/2$，写 $a=1/2-f$。这 $m$ 块首次达到截长 1 的高度 $t=u+s c$ 中至少一个不小于 $a$，否则全部达到时空档仍窄于 $m$。该块在带内的面积至多
$ s c/2+(1/2-t)/c<=1/2-t/2+(1/c-1)(1/2-s c)<=1/2-0.39t. $
末步用 $(1/c-1)(1/2-s c)<=0.11s c$，因 $s>0$ 时左端除以 $s c$ 至多 $2s(1/2-s/sqrt(2))/(1+1/sqrt(2))<0.11$。用此块的实际面积后，缺额至少 $1/16+0.14a-a^2/4-O(r)>=1/16-O(r)$。

== 八条薄条若同时取等
每条薄条贡献至少 $1/8-o(1)$，总和至多 $1+o(1)$。故每条半轴都有 D，薄条之外的条纹外空隙趋零。取横轴上一块 D，中心为 $(a,0)$，$a>0$。由中心 A 和右壁的限制，$a>=1/2+1/sqrt(2)$，$L/2-a>=1/sqrt(2)$。把该 D 的中心移到原点，开半带 $(-1/2,1/2) times (1/2,infinity)$ 的任意紧子集最终都在框内、薄条之外。其上条纹面积也趋零。由砖心间距至少 1，逐个有界区域抽子列取得覆盖该开半带的局部极限。开半带与 D 内部相交，任两块内点可用避开顶点且横过边的折线连接。因此沿途各块共享正长边段，取向均为 D。这要求任意多块倾角接近 $45 degree$，与 $T=O(1)$ 矛盾。命题 3 得证。
#aside[中心为 D 时，若能直接换为正放块，也归于上述矛盾。若有其他砖进入中心正放块的内部，本论证仍未排除这种情形。]

#pagebreak()
#set par(leading:.92em,spacing:1.14em)
#set text(size:12pt)
#sub[索引　/　记号与文献]
= 从公式回到证明 <pg27>
#tbl((1.28fr,3.55fr,.87fr),pad:7.7pt,
[记号],[含义],[对应页],
[$s,s_G,Delta_G$],[普通边长、对称边长及其差],[#go(2)[第 2 页]],
[$d_n,nu_n$],[距上方整数的差距、从平方数起的归一化增量],[#go(2)[第 2 页]],
[$A,alpha,beta$],[普通系数及单中线的两个方向系数],[#go(2)[第 2 页]],
[$L,r,W,E,w$],[边长、小数部分、空隙面积、$L^("3/5")$、$W/E$],[#go(3)[第 3 页]],
[$j,m$],[沿线升降次数、样本线数],[#go(8)[第 8 页]],
[$d,e,R$],[两档倾角的尺度、典型倾斜区间的长度尺度],[#go(9)[第 9 页]],
[$B,T,N$],[低于阈值的变差、高于阈值的变差、短窗回落],[#go(9)[第 9 页]],
[$p,Q,a_*$],[合格线比例、沿线能量下界、取等时的入口上限],[#go(10)[第 10 页]],
[$theta,I$],[真实倾角的绝对值、近似承载倾斜的区间并],[#go(13)[第 13 页]],
[$S,P_S,N_S,J_S$],[比较段、段内峰值成本、回落成本、跳变测度],[#go(20)[第 20–21 页]])
#cap[附录 B 从#go(24)[第 24 页]起使用独立的局部记号。]

== 原始来源与版本说明
#set text(size:10.7pt)
#set par(leading:.8em,spacing:.98em)
Hakan Karakuş 的工作稿与源码固定到以下同一次提交。绿色链接指向原稿或对应证明文件，紫色页码可在本文内跳转。
#block(inset:6pt,fill:rgb("#edf3f6"))[#text(font:"DejaVu Sans Mono",size:9pt)[#link("https://github.com/Hakkush-07/square-packing/tree/"+sha)[#sha]]]

#ref("papers/a-four-orientation-upper-bound-for-square-packing.tex","[K1] A four-orientation upper bound for square packing")。§§2、6、7 给出梯形端部、斜堆叠及靠近整数时的一致上界。

#ref("papers/sharp-waste-at-a-fixed-fractional-part.tex","[K2] Sharp waste at a fixed fractional part")。§§2–5 给出六项变差估计、起点选线、路径相位和回落估计。

#ref("papers/the-first-extra-square-and-the-waste-transition.tex","[K3] The first extra square and the waste transition")。§§2–5 给出临界区的预留、稳定性、全区间结果及普通边长公式。

#link("https://evand.github.io/square-packing/problems.html")[#text(fill:teal)[Evan Daniel，Square Packing Atlas · Open Problems，§4]] 讨论整体复制与对称性。本文不主张已完成优先权核查。

#aside[#link("https://github.com/ZzxsA/GPT-Proof/blob/8c99ad67bc2ad7eadcbd994df289d22ca4603b50/research/square-packing-symmetry/v1/main.typ")[公开稿 v1]　v2 区分了最坏代价的紧阶和精确系数，并给出成本乘积不等式、取等条件和取向数界。v3 保留 v2 的署名与结论范围，重排证明，补充图示及交叉引用。本文没有重跑前作的完整 Lean 库，新增证明仍待独立复核。]
