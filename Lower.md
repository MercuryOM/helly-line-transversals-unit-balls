> **研究稿 v0.2 · 三路内部 AI 审查未发现阻断性缺口。Lean 形式化进行中，尚未经过外部同行评议。** [审查摘要](Review.md)

# 下界手证　任意 d ≥ 3 的 4d−4 个严格不交单位闭球

这是本轮提出的构造。证明不调用四球定理、七球定理或拓扑 Helly 定理。结论是全族没有闭截线，删任意一球却可同时穿入余球的内部。文末有小型三维有理例子和一般维生成器。

## 1　设计

沿纵轴 $z$ 写横坐标 $(x,y)\in\mathbb R\times\mathbb R^m$，$m=d-2\ge1$。两只中心球迫使截线有足够大的正或负 $x$ 斜率。两组远球各压住一个符号。每组需要 $2m+1$ 个线性约束，删一个后可用 $y$ 的平移和斜率同时补偿其余 $2m$ 个约束。关键在于补偿给中心球带来的损失是二次的。

置 $k=2m+1,\ N=2k$。取 $G_+=\{1,\dots,k\}$ 和 $G_-=\{k+1,\dots,N\}$，$s_t=\pm1$ 表示所在组。选横向向量 $q_t\in\mathbb Q^m$，要求每组的行
$$
L_t=(q_t,tq_t)\in\mathbb Q^{2m}
$$
任意 $2m$ 行独立，且有严格正权 $\sum_{t\in G_s}\lambda_t L_t=0$。另要求 $h_t=\sqrt{1+\|q_t\|^2}\le5/3$ 为有理数。

具体取 $v_t=(1,t^2,\dots,t^{2m-2})$，$b_t=4\|v_t\|^2-1$，$p_t=\prod_{j\in G_{s_t},j\ne t}(t-j)$，令
$$
q_t=\frac{4\,\mathrm{sgn}(p_t)}{b_t}v_t,\quad
h_t=\frac{b_t+2}{b_t},\quad
\lambda_t=\frac{b_t}{4|p_t|}.
$$
行重排坐标并除去非零系数即 Vandermonde 行，幂次从 0 到 $2m-1$。Lagrange 插值中比较 $X^{2m}$ 的系数给出 $\sum t^j/p_t=0$ 对所有这些幂成立。由 $b_t\ge3$ 得到所需范数界。

## 2　与参数无关的常数

对 $U\in\mathbb R,\ Y,V\in\mathbb R^m$，定义
$$
\Lambda_t=-s_t t U+L_t(Y,V),\quad R=\max_t(-\Lambda_t),\quad
D=\max(|U|,\|Y\|,\|V\|),\quad W=\sqrt{U^2+\|V\|^2}.
$$
各组按正权取平均，记 $\bar t_s$ 为加权平均下标，得到 $s\bar t_s U\le R$，故 $|U|\le R$。又 $L_t(Y,V)\ge-(1+N)R$，由正权零和，每组也有反向界。只看正组，令
$$
B=(1+N)\frac{\sum_{G_+}\lambda_t}{\min_{G_+}\lambda_t},\qquad
C=\max(1,B\sum_{ij}|(M^{-1})_{ij}|),
$$
其中 $M$ 为正组前 $2m$ 行。于是 $|L_t(Y,V)|\le BR$ 对正组成立，$D\le CR$。这里用了欧氏范数不超过各坐标绝对值之和。也可用任何经证明的较小 $C$。

先固定整数 $T\ge4,\ T^2>16C$。再取充分小的有理数 $0<\delta<1/2$，置 $c=1-\delta$。最后取充分小的有理数 $0<\epsilon<1/N$。先后次序不可倒置。第 4、5 节分别说明如何选。

## 3　球心

所有半径均为 1。令
$$
a=1+\epsilon^2/(2T^2),\qquad A=(0,a,0),\quad B_0=(0,-a,0).
$$
远球球心为
$$
P_t=(Tt,r_t n_t),\qquad n_t=(-s_t,q_t)/h_t,\qquad
r_t=1-c\epsilon t/h_t .
$$
$n_t$ 是单位向量，$0<r_t<1$。中心距 $2a>2$，其余任意一对仅纵坐标差就至少为 $T$。共 $N+2=4d-4$ 个球。全部坐标有理。

## 4　排除所有公共截线

若有截线，它遇到中心球和最远球的两点纵坐标相差至少 $NT-2>0$，故可按纵坐标写成
$$
\ell(z)=(z,X+zU/T,Y+zV/T).
$$
这两点横向距离至多 $a+1+r_N+1<5$，因此 $W\le 5T/(NT-2)<4$。这一步先控制任意截线，未假定它接近纵轴。

对任意单位横向向量 $n$，线包含于超平面
$$
n\cdot(x,y)-z\,n\cdot(U,V)/T=n\cdot(X,Y).
$$
球心到该面的距离必须不超过 1。对中心球取 $n=e_x$，两式给出
$$
a+|X|\le\sqrt{1+U^2/T^2},\qquad |U|\ge\epsilon,\quad |X|\le U^2/(2T^2).
$$
对远球取 $n=n_t$，得到
$$
r_t-n_t\cdot(X+tU,Y+tV)\le\sqrt{1+(n_t\cdot(U,V))^2/T^2}
\le1+W^2/(2T^2).
$$
乘 $h_t$ 并代入 $r_t$，左侧涉及 $-s_t X+\Lambda_t$，故
$$
-\Lambda_t\le c\epsilon t-s_tX+h_tW^2/(2T^2)
\le c\epsilon t+E,\qquad E=4W^2/(3T^2).
$$
由于 $W^2\le4\sqrt2 D\le6D$，有
$$
D\le C(N\epsilon+E)\le CN\epsilon+8CD/T^2,\qquad D\le 2CN\epsilon .
$$
再按两组分别加权平均，得到 $s\bar t_s U\le c\epsilon\bar t_s+E$，故
$$
|U|\le c\epsilon+E\le (1-\delta)\epsilon+
\frac{8(2CN)^2}{3T^2}\epsilon^2<\epsilon
$$
只需 $\epsilon$ 满足最后的严格不等式。这与中心球的必要条件矛盾。整个排除仅用必要条件，故切触和远处的解一并排除。

## 5　每个删除子族都有严格截线

删去中心球之一，取平行纵轴的线，$y=0$，$x$ 取余下中心球同号的 $\epsilon^2$。到该球心距离 $a-\epsilon^2<1$，各远球心距离至多 $r_t+\epsilon^2<1$，只要 $\epsilon<\min_t ct/h_t$。

删去远球 $i$，记 $s=s_i$，求唯一 $(Y_i,V_i)$ 使
$$
L_t(Y_i,V_i)=3t,\quad t\in G_s\setminus\{i\}.
$$
这是上面的可逆方阵，解与 $\delta,\epsilon$ 无关。取
$$
u=s(1+\delta),\quad y_0=\delta Y_i,\quad v=\delta V_i,\quad
\ell_i(z)=(z,\epsilon zu/T,\epsilon(y_0+zv/T)).
$$
在 $z=Tt$ 处写 $w_t=(tu,y_0+tv)$。到远球心的距离平方精确等于
$$
\|n_t-\epsilon(w_t+ct n_t/h_t)\|^2
=1-\frac{2\epsilon}{h_t}\big(ct-s_ttu+\delta L_t(Y_i,V_i)\big)
+\epsilon^2\|w_t+ct n_t/h_t\|^2 .
$$
括号在同组余球为 $\delta t>0$，在另一组为 $2t+\delta L_t(Y_i,V_i)>0$，后一条件由先选小 $\delta$ 保证。再选小 $\epsilon$ 即严格命中。

对中心球记符号 $\eta=\pm1$。正交投影公式给出球心到线的距离平方
$$
a^2+\epsilon^2\|y_0\|^2-
\frac{(\eta a\epsilon u-\epsilon^2 y_0\cdot v)^2}{T^2+\epsilon^2(u^2+\|v\|^2)}.
$$
减 1 再除以 $\epsilon^2$ 的极限为
$$
\delta^2\|Y_i\|^2-(2\delta+\delta^2)/T^2<0
$$
只需预先让 $T^2\delta\|Y_i\|^2<2$。两个符号都严格成立。有限个条件可同时满足，先取统一 $\delta$，再取统一 $\epsilon$。这样每次删除后连开球都能命中。结合第 4 节即得下界。不存在需要按删除对象改变球心的问题。

## 6　三维独立短证书

[eight.py](eight.py) 用 $T=100,\delta=10^{-12},\epsilon=10^{-20}$，两组三行均为 $q=(4/3,-4/3,4/3)$ 的顺序，权为 $(1,2,1)$。可用 $C=100$。事实上每组 $\sum\lambda_t\Lambda_t=-4s\bar t_s U\le20R$。每行 $\Lambda_t\ge-R$，所以 $\Lambda_t\le23R$，进而 $|q_t(Y+tV)|\le29R$。以 $t=1,2$ 解出 $Y,V$，二者绝对值均不超过 $3\cdot(3/4)\cdot29R<100R$。于是 $D\le1200\epsilon,\ E\le384\epsilon^2<\delta\epsilon$。这是排除全部八球截线的有理常数证明。

[eight.json](eight.json) 给出球心、每次删球的线及对每球的 $1-\mathrm{dist}^2$。脚本以 Fraction 核对 28 对距离、56 个正余量、8 个负余量与排除常数，见 [日志](eight.log)。最小正余量约 $2\cdot10^{-56}$，双精度会丢失符号。

[rational.py](rational.py) 实现一般维有理构造，按公式取 $C$，再倍增 $T$、二分缩小 $\delta,\epsilon$，直接用点线距离验算每次删除。其输出和八球短例参数不同。已运行的维数见 [日志](rational.log)。一般证明依赖第 1 至 5 节，不依赖样例外推。
