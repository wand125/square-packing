# 整数よりわずかに短い辺の正方形への単位正方形の充填

*wand125 · 作業稿 第1版 · 2026年12月14日*

## 要旨

一辺 $K$ の正方形に並べた $K^2$ 枚の単位正方形のうち、箱の縦横を少し縮めても何枚を残せるか。すべての整数 $K\ge2$ で、取り除く枚数を $25K^{3/8}$ 未満に抑える構成を与える。斜めの帯の両端に、それぞれ同じ角度で列を二組置く。二組目は一段高い。間の隙間を三つの台形に分け、最も長い部分を埋める列が境界に接するように二組目の位置を選ぶ。$2^{92}$ までは2,778個の整数区間による検算、それを超える範囲には一組の有理数の評価を使う。別の縮尺を選ぶと、$K$ が無限大に近づくときの先頭の係数は約 $21.649745$ になる。

## 1. 欠損と二つの上界

内部が互いに交わらない閉じた単位正方形 $N$ 枚を含む正方形の最小辺長を $s(N)$ とする。各正方形を回転してよい。整数 $K\ge2$ に対して

$$
 c^*(K)=\max\{j\in\{0,\ldots,K^2-1\}:s(K^2-j)=K\}.
$$

と置く。面積と格子から $s(K^2)=K$ である。辺長を **厳密に $K$ 未満** とした一つの構成について、減った枚数を $C=K^2-N$ と書く。さらに何枚か取り除いても同じ箱に入るので、達成できる最小の $C$ は $c^*(K)+1$ である。この差と狭義不等式の丸めにより、(1) では 2 を引く。

**定理1.** すべての整数 $K\ge2$ に対して、$0<C<K^2$ で次を満たす配置を構成できる。

$$
 \begin{gathered}
 s(K^2-C)<K,\qquad C<25K^{3/8},\\
 \boxed{c^*(K)\le\lceil25K^{3/8}\rceil-2.}
 \end{gathered}\tag{1}
$$

**定理2.** 整数 $K$ が無限大に近づくとき、次が成り立つ。

$$
 \boxed{c^*(K)\le64\left(\frac{\sqrt2}{6}\right)^{3/4}K^{3/8}
                         +O(K^{7/20}).}\tag{2}
$$

上界の指数 $3/8$ は [Sungjoon Ryu の定理1.1](https://github.com/squarepacker/k2-minus-c-upper/blob/v1.1/paper/paper.tex) による。そこでの上界の一つは $K\ge3.4\cdot10^{26}$ で $40.62K^{3/8}+1.4\cdot10^{-5}$ である。[Hakan Karakuş](https://github.com/jlevy/squares/issues/1117#issuecomment-7472276309) は同じ次数の下界 $\Omega(K^{3/8})$ を報告した。[Erdős と Graham](https://mathweb.ucsd.edu/~ronspubs/75_06_squares.pdf) の帯と、[Hong Duc Bui の第3～4節](https://arxiv.org/abs/2508.04603v2) および Ryu の第6～8節にある斜めの列と水平な行を使う。ここで変えるのは、各端を幅の方向に分け、高さの異なる二組の間も埋める点である。

単純な拡張で欠損がどう変わるかを先に述べる。辺長 $L<K$ の配置を縦横に $d$ 組ずつ繰り返すと、$dK$ での欠損は $d^2C$ になる。$K-1\le L<K$ のとき、隣り合う二辺の外側に整数幅 $j$ の格子を足すと、辺長 $L+j$ にさらに $2j(K-1)+j^2$ 枚入る。$K+j$ での欠損は $C+2j$ である。以下では、元の箱の中で傾いた境界を使う構成を縮尺を変えて繰り返す。

第2～4節で配置を定める。第5節は $2^{92}$ までの (1) を厳密計算で示し、第6～9節はそれより大きいすべての $K$ を扱う。第10節では有限範囲の計算に依存せず (2) を証明する。第11節で Evan Daniel の二つの比較先との枚数差を調べる。本稿は AI の支援を受けて作成した証明案であり、査読と形式検証を受けていない。

## 2. 斜めの列と水平な行

$\chi,z,L>0$ とし、$0\le x\le L$、$0\le y\le r(x)=\chi+zx$ の台形を $\mathcal T(\chi,z,L)$ と書く。回転角の半角の正接 $0<t<1$ を選び、

$$
 \begin{gathered}
 a=\frac{1-t^2}{1+t^2},\quad u=\frac{2t}{1+t^2},\quad
 q=1-a,\quad T=u/a,\quad \lambda=1/a,\quad d=1+zT,\\
 w=u-za,\quad Z=\frac{qd}{z\lambda},\quad
 \kappa=(\lambda-1)Z=\frac{q^2d}{z},\quad c=T+\lambda-1 .
 \end{gathered}
$$

と置く。$z\le T<1$、$0<\kappa<T$ とする。傾けた正方形の辺は $(a,u)$ と $(-u,a)$ である。座標 $\xi=x+Ty$ での変位はそれぞれ $\lambda$ と $0$ で、上辺の条件は $dy\le\chi+z\xi$ になる。

**ブロックの補題.** 整数 $M,P\ge1$ と切片 $s$ を、次を満たすように取る。

$$
 s\ge MT,\qquad \eta=r(s)-\varrho(M)\ge0,\qquad
 \varrho(M)=Mad+w .\tag{3}
$$

$e=s+P+c$、$V=e+P(\lambda-1)$ と置く。直線 $y=r(x)$ の下で次の境界に挟まれた部分に $MP$ 枚置ける。特に $e\le L$ ならブロック全体が台形に収まる。

$$
 s-Ty\le x\le \min\{e-(T-\kappa)y,\ V-Ty\}.\tag{4}
$$

$0\le i<P$、$0\le j<M$ に対し

$$
 J_i=\min\{M,\lfloor i/Z\rfloor\},\qquad
 p_j=\min\{P,\lceil(j+1)Z\rceil\}.
$$

とする。列 $i$ は $(s+i\lambda-J_iT,J_i)$ を起点に $(-u,a)$ の方向へ傾いた正方形を $M-J_i$ 枚、行 $j$ は $(s+p_j\lambda-jT,j)$ を左下に右へ軸に平行な正方形を $P-p_j$ 枚置く。空の列と行は省く。

列 $i$ で $y-zx$ が最大になるのは右上の頂点である。そこで $y=Ma+qJ_i+u$、$\xi=s+(i+1)\lambda$ となる。$du-z\lambda=w$ と $qdJ_i\le zi\lambda$ により (3) から上辺を越えない。最小の $x$ は $s+i\lambda-J_iT-(M-J_i)u\ge0$ 以上である。空でない行の左端では次が成立する。

$$
 r(s+p_j\lambda-jT)\ge (Ma+(j+1)q)d+w-jzT\ge j+1 .
$$

列同士は $\xi$、行同士は $y$ で分かれる。$J_i\le j$ の列はちょうど $p_j$ 本で、行 $j$ とは $\xi$ で分かれる。残りの列は行 $j$ と高さで分かれる。従って斜めの列は計 $\sum_j p_j$ 枚で、水平な行が $MP$ 枚までの差を埋める。

(4) の右側の第一の上界は、空でない列については

$$
 \xi-\kappa y\le s+(i+1)\lambda-\kappa J_i
       \le s+i+\lambda+\kappa\le e .
$$

から従う。行の右上では同じ座標が $s+P+(\lambda-1)p_j-j\kappa+T-\kappa\le e$ となる。右側の二直線は高さ $J=P/Z$ で交わる。空でない水平な行は $J$ より上に達せず、すべての列で $\xi\le s+P\lambda\le V$ なので (4) が従う。$P=0$ の空のブロックは $c=0$ とする。

## 3. 帯の各端に二組置く

### 箱と帯

整数 $2<b<K$ を選ぶ。第2節の式で $t_b=1/b+1/b^3$ とした余弦と正弦を $\gamma,\sigma$ とする。

$$
 z=\sigma/\gamma,\quad W=b\gamma+\sigma,\quad
 0<\epsilon=b-W=\frac{2t_b(bt_b-1)}{1+t_b^2}<\frac3{b^3},
 \quad L_0=K-\epsilon .
$$

と置き、左下に $(K-b)\times(K-b)$ の格子を置く。右の帯では $(S,\ell)=(K,L_0)$、格子の上の帯では $(S,\ell)=(K-b,K-b)$ とする。帯の座標ではどちらも $[0,W]\times[0,\ell]$ であり、箱への写像はそれぞれ $(x,y)\mapsto(K-b+x,y)$ と $(x,y)\mapsto(y,L_0-x)$ である。

帯ごとに整数 $m$ を選び、$R=S-2m>0$ とする。中央の $bR$ 枚は $0\le i<b$、$0\le j<R$ での起点 $(\sigma+i\gamma,y_0+j/\gamma+i\sigma)$、辺 $(\gamma,\sigma),(-\sigma,\gamma)$ で指定する。ここで

$$
 \begin{aligned}
 y_0&=\frac{\ell-(R-1)/\gamma-b\sigma-\gamma}{2},\\
 \chi&=y_0-\sigma z=m/\gamma-D_0,\\
 D_0&=\frac{(S-1)/\gamma+b\sigma+\gamma-\ell}{2}+\sigma z .
 \end{aligned}\tag{5}
$$

と置く。同じ行の正方形は辺を共有する。行 $j$ の $y-zx$ は $\chi+j/\gamma$ と $\chi+(j+1)/\gamma$ の間にある。$\ell-2\chi-zW=R/\gamma$ なので、$\chi>0$ なら $\mathcal T(\chi,z,W)$ とその半回転像 $(x,y)\mapsto(W-x,\ell-y)$ が空く。以下では一端だけを扱う。

### 二組目を一段高くできる理由

帯の傾き $z$ に対して第2節の $t=1/v$ を使う。左右の余白を $D_l,D_r$、間に空ける幅を $F$ として

$$
 \begin{aligned}
 m&=\left\lceil\frac{D_0+w-zD_l}{1/\gamma-a+zqT}\right\rceil,
 &s&=D_l+mT,\\
 s_2^0&=s+\frac{a+zu}{z},
 &I&=\lfloor s_2^0-s-c-F\rfloor,\\
 s_2&=s_2^0+\Delta,
 &J&=\lfloor W-s_2-c-D_r\rfloor,\\
 e&=s+I+c,
 &e_2&=s_2+J+c .
 \end{aligned}\tag{6}
$$

とする。$0\le\Delta<2$ である。$(s,M,P)=(s,m,I)$ と $(s_2,m+1,J)$ の二組を使う。$m$ の式の切り上げで一組目の (3) が成立する。第5節では $s$ を左に動かして $\eta=0$ とし、その $s$ で $s_2^0$ を計算する場合もある。$z(s_2^0-s)=ad$ なので二組目で $\varrho$ が一段分増え、さらに $z\Delta$ だけ余裕ができる。角度を変えずに、両方を同じ右上がりの上辺に沿わせられる。

$\tau=T-\kappa$、$L_r=(\chi+ze_2)/(1+z\tau)$ とする。両端に次の台形と写像を使う。$s\ge T\chi$、$e_2\ge \tau L_r$ を要する。

| 領域 | $(\chi',z',L')$ | $(x,y)$ |
|---|---|---|
| 左 | $(s-T\chi,T,\chi)$ | $(y',\chi-x')$ |
| 右 | $(W-e_2,\tau,L_r)$ | $(W-y',x')$ |

左右の枚数を $N_l,N_r$、間の隙間の枚数を $N_m$ とする。$K^2$ から格子、二本の帯の中央、四つの端の枚数を引けば、次の式を得る。

$$
 C=2\sum_{\mathrm{bands}}\{mb-mI-(m+1)J-N_l-N_r-N_m\} .\tag{7}
$$

![帯の一端の四本の切り口と隙間にできる三台形](https://wand125.github.io/square-packing/papers/square-deficiency/figures/cuts-ja.svg)

*図1. 切片 $s,e$ の間と $s_2,e_2$ の間にそれぞれ一組置く。下図は隙間を新しい座標で見たもの。角度と幅は説明のために誇張した。*

### 間の隙間を埋める

隙間の境界は $x+\tau y\ge e$、$x+Ty\le s_2$ である。距離を保つ変換

$$
 x=s_2-aX-uY,\qquad y=-uX+aY .
$$

を使う。この二つの条件と $0\le y\le\chi+zx$ は次のように書ける。

$$
 \begin{gathered}
 0\le X\le W_m-\zeta Y,\qquad TX\le Y\le H+S_m X,\\
 W_m=\frac{s_2-e}{a+u\tau},\quad
 \zeta=\frac{a\kappa}{a+u\tau},\quad
 H=\frac{\chi+zs_2}{a+zu},\quad S_m=\frac{u-za}{a+zu}.
 \end{gathered}\tag{8}
$$

(5) より $2(m-\chi)=R(1/\gamma-1)+S-\ell+b\sigma+\sigma z>0$ である。一組目で $e\ge\tau\chi$ なので $y\le\chi+zx$ と $x+\tau y\ge e$ から $x\ge0$、反対側から $x\le s_2\le W$ である。$0<G<H/2$ を選び、$U=H-G$、$X_b=W_m-\zeta G$、$X_t=W_m-\zeta(H+S_mW_m)$ と置く。$X_b,X_t>0$、$0<S_m<T$、$G\ge TX_b$ の下で次の三台形を使う。

| 領域 | $(\chi',z',L')$ | $(X,Y)$ |
|---|---|---|
| 下 | $(G-TX_b,T,X_b)$ | $(X_b-x',G-y')$ |
| 上 | $(G,S_m,X_t)$ | $(x',U+y')$ |
| 中央 | $(W_m-\zeta U,\zeta,U-G)$ | $(y',U-x')$ |

二組の列は隙間を越えて交わらない。向かい合う境界線の交点は高さ $y=(s_2-e)/\kappa$ にある。直線 $x+Ty=s_2$ 上で上辺の高さは $y=aH$ である。$X_t>0$ より $s_2-e>a\kappa H$ なので、交点は上辺より高い。実際、両方に属する点では $y\ge(s_2-e)/\kappa$ と $y\le(\chi+ze)/(1+z\tau)<(s_2-e)/\kappa$ が同時に成立することになり、矛盾する。

$Y=G,U$ が三つを分ける。$Y=G$ で幅は $X_b$ となり、それより上では減少する。$U$ より上では $Y\le H+S_mW_m$ を使う。下と上に残る幅はそれぞれ高々 $\zeta(G-Y)$ と $\zeta(H+S_mW_m-Y)$ なので、切り捨てる面積は次で抑えられる。

$$
 \frac{\zeta}{2}\{G^2+(G+S_mW_m)^2\}\le\zeta(G+TW_m)^2 .\tag{9}
$$

## 4. 台形の斜辺に沿って埋める

ブロックを続けて置いた後、二通りの方法で閉じる。一つ目は水平な行で終える。二つ目はさらに小さな台形を残し、そこに一つ目の方法を使う。この節の $z$ は対象の台形の傾きである。

### 切り口を順に選ぶ

整数 $n\ge2$ を縮尺とし、$Q=n^{10}$、$t=\alpha/n$ とする。左右に $D_l,D_r\ge0$ を空け、初めの高さと切片を

$$
 M=\left\lceil\frac{\chi+zD_l-w}{a-qzT}\right\rceil,\qquad
 s_0=\frac1Q\left\lceil Q\frac{\varrho(M)-\chi}{z}\right\rceil .
$$

と置く。$a-qzT>0$ を要する。$ad-zT=a-qzT$ から $s_0\ge MT+D_l$、$0\le\eta<z$ を得る。$M\ge\lfloor\chi\rfloor$、$s_0<L-D_r$ で各ブロックの条件が成立するときに列を続ける。短い台形でも使える別の配置として、$0\le i<\lfloor L\rfloor$ の各列に $\lfloor\chi+zi\rfloor$ 枚ずつ積める。

現在の切片 $s$ で、$T'\le T-\kappa$ を満たす $Q^{-1}\mathbb Z$ 上の最大の $t'\in(0,1)$ を選ぶ。新しい角度で計算し直した量にはダッシュを付ける。次の切り口を

$$
 \begin{aligned}
 c_Q&=Q^{-1}\lceil Qc\rceil,\qquad
 M'=\left\lfloor\frac{Md'-w'}{a'd'}+\frac12+\delta_b\right\rfloor,\\
 P&=\left\lceil\frac{\varrho'(M')-\chi}{z}-s-c_Q\right\rceil,\qquad
 s'=s+P+c_Q .
 \end{aligned}\tag{10}
$$

で試す。第5節で指定する場合を除き $\delta_b=0$ である。$P,M'\ge1$ を要する。$s'\le L-D_r$ なら $s'\ge M'T'$ を確認し、$MP$ 枚置いて $s'$ から続ける。$P$ の切り上げにより $0\le\eta'<z$ となる。(4) から前のブロックと分離し、$s$ は毎回 1 以上増える。試した切片が $L-D_r$ を越えたら、その一歩を採用せず、次の二通りのいずれかで閉じる。

### 水平な行で閉じる

$D_l=D_r=0$ とする。最初の傾き $T_0$ を使い、初めの切り口の左には $0\le j<\lfloor\chi\rfloor$ の各行に $x=0$ から $\lfloor s_0-(j+1)T_0\rfloor$ 枚置く。最後の切片 $s$ で試した列数を次の $P$ で置き換える。

$$
 \begin{gathered}
 P=\min\{\lfloor(L-s)/\lambda\rfloor,\lfloor MZ\rfloor\},\\
 v=s+\lambda P,\qquad Y=r(v)/d,\qquad H=\lfloor Y\rfloor .
 \end{gathered}
$$

$0\le H\le M$、$v\ge TH$、$P-1<(H+1)Z$ を確認する。第2節の斜めの列と $0\le j<H$ の行の起点はそのまま使う。$W_j=\min\{P,(j+1)Z+1\}$ として、各行の枚数 $n_j$ と列も含めた合計 $N_0$ を次のようにする。

$$
 \begin{aligned}
 n_j&=\lfloor L-s+jT-(\lambda-1)W_j\rfloor-p_j,\\
 N_0&=P(M-H)+\sum_{j=0}^{H-1}\lfloor L-s+jT-(\lambda-1)W_j\rfloor .
 \end{aligned}\tag{11}
$$

実際、$p_j\le W_j\le P$、$L-s\ge\lambda P$ なので枚数は非負で、行の右端は $L$ を越えない。$p_j=P$ でも $r(v-jT)=Y+zT(Y-j)\ge j+1$ なので左端で上辺を越えない。すべての $J_i\le H$ より $\sum_{j<H}p_j=PH-\sum_i J_i$ であり、合計が従う。

さらに $j=H,H+1,\ldots$ で $x=T+(j+1-\chi)/z$ から $L$ まで入るだけ置き、初めて空になった行で止める。$j+1>Y$ より $x+jT>v$ となり、列と分離する。$j=H$ で $x>v-HT\ge0$ なので、最初の行の起点も正である。

### 折れ線で閉じる

初めの切り口で $M_0\ge\chi$ とする。左に $\mathcal T(s_0-T_0\chi,T_0,\chi)$ を $(x,y)=(y',\chi-x')$ で置く。その上の三角形では整数 $j\ge0$ の行 $y=\chi+j$ に、$(j+1)/z$ から $s_0-T_0(\chi+j+1)$ まで入るだけ置く。

最後の切り口では次の $P$ で第2節のブロックをそのまま使う。

$$
 P=\max\{0,\min\{\lfloor L-D_r-s-c\rfloor,\lfloor MZ\rfloor\}\}.
$$

$e,V$ は (4) の値とし、$J=P/Z$、$Y=r(V)/d$ とする。$e\le L-D_r$ であり、

$$
 Y=Ma+qJ+(w+\eta+zc)/d\ge J .
$$

が成り立つ。$V\ge TY$ を確認する。(4) の右に次の二台形を置き、長さが 0 のものは省く。$\tau=T-\kappa$ とする。

| 高さ | $(\chi',z',L')$ | $(x,y)$ |
|---|---|---|
| $[0,J]$ | $(L-e,\tau,J)$ | $(L-y',x')$ |
| $[J,Y]$ | $(L-e+\tau J,T,Y-J)$ | $(L-y',J+x')$ |

二つの左辺は高さ $J$ でつながり、高さ $Y$ で上辺に達する。整数 $j\ge0$ の行 $y=Y+j$ では $(Y+j+1-\chi)/z$ から $L$ まで入るだけ置く。新たな三つの台形は水平な行で閉じる方法を使う。軸に平行な列の方が多い場合や最初の切り口が入らない場合はその列を使う。

![折れ線とその右にできる二つの台形](https://wand125.github.io/square-packing/papers/square-deficiency/figures/fold-ja.svg)

*図2. 高さ $J$ で折ると (4) の右側の二直線の間の三角形を再利用できる。破線は切り口の延長と高さを示す。図の寸法は模式的なものである。*

## 5. 有限範囲の区間ごとの検算

$2\le K\le32$ では $(K-1)\times(K-1)$ の格子を使う。$C=2K-1$ で、31個の整数の不等式 $C^8<25^8K^3$ が成立する。残りの $2^{92}$ までの整数を、隙間のない閉整数区間 $[l,k]$ で覆う。

**短縮の補題.** $k$ で構成し、$b<l$ と各帯の $R>k-l$ を確認する。$l\le K\le k$ に対し、格子の二辺と各 $R$ を $k-K$ ずつ減らす。端の配置はその端からの相対座標を保つ。特に左の台形の写像には元の $\chi$ を使う。(5) の $y_0$ は $(k-K)(1/\gamma-1)/2$ だけ増えるので、両端は引き続き収まる。一端の欠損は $mb$ から端の枚数を引いた値のままである。従って次を調べればよい。

$$
 0<C<2l-1,\qquad C^8<25^8l^3 .\tag{12}
$$

端の構成の種類ごとに、使用した区間数を示す。

| 範囲 | 区間数 | 一端の配置 |
|---|---:|---|
| $32<K\le2^{15}$ | 160 | 軸に平行な列、$m=2$ |
| $2^{15}<K\le2^{33}$ | 336 | 一組を水平な行で閉じる |
| $2^{33}<K\le2^{92}$ | 2,282 | 二組と五つの台形 |

最初の範囲では $b=\lfloor\sqrt{2k}\rfloor$ とする。次の範囲では $r$ を $(3k/5)^{1/5}$ の最近整数とし、$b=r^3+3r$、$t=1/r$ とする。第2～3節の記号で

$$
 \begin{aligned}
 M&=\left\lfloor\frac{D_0+1/\gamma+w}{1/\gamma-a+zqT}\right\rfloor,
 &m&=M-1,\\
 s_*&=(\varrho(M)-\chi)/z,\quad \ell_*=c+b-W,
 &s&=\lceil s_*+\ell_*\rceil-\ell_* .
 \end{aligned}
$$

と置き、$s_0=s$、$L=W$ で左の行と (11)、さらに右上の行を使う。第三の範囲では $\Delta=0$ とした (6) と第4節の水平な行で閉じる方法を使う。パラメーターの組 0～13 では (6) の $s$ を $(\varrho(m)-\chi)/z$ とし、(10) の $\delta_b=4\lfloor Q\sqrt z\rfloor/Q$ は各台形の傾きで計算する。組 14 では (6) のまま、$\delta_b=0$ とする。丸めの境をずらすと短い台形で切り口の数が変わりうる。接触と分離の判定はどちらも同じである。

**証明書.** [区間表](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/README.md#interval-file) に再現に必要な整数をすべて収録した。[形式と検算方法](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/README.md) に各数の縮尺と表を一から作る手順を示す。配置の探索は要らない。[Python](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/check.py) と [C++・GMP](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/check.cpp) の両方で、各枚数、ブロックの条件、短縮と (12) を再計算した。各帯は一端ずつ数え、採用した中間ブロックは計4,039,288個、区間の右端の欠損の和は $\sum C=36\,893\,768\,240\,716$ となった。$C/l^{3/8}$ は次の区間で最大となる。

$$
 [l,k]=[13\,354\,663\,937,13\,388\,218\,368],\qquad C=156\,694 .
$$

比は約 $24.99999983$ である。狭義不等式は丸める前に 8 乗した整数で検査する。二つのプログラムは同じ幾何の補題を実装する。

**短縮を座標で検査する。** [六つの区間](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/geometry.py) で単位正方形を敷き詰めた長方形の族を作り、両端に第11節の分離軸の検査を適用した。二つは表の最初の二種類に対応する。四つは座標での検算ができる規模に二組の列を縮小したものである。全12配置が検査を通った。一方、$y_0$ の移動量を左の台形にも加えると、二組の列を使う四つすべてで短縮後に重なりが生じた。この検査は写像の確認に用いた。全域の証明には (3)～(12) を用いる。

別の[座標証明書](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/COORDINATES.md)には、二組の列を初めて使う区間と上記の区間の両端、および第11節の $K=10^{11}$ の配置を収録した。各ファイルは局所座標と合同変換を記録する。[検算器](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/hulls.py) は各組の中で平行移動した長方形の分離を確かめ、組同士の凸包を分離し、最後の凸包が箱に収まることを確認する。構成の式は使わない。$K=10^{11}$ では 547,582 組の記録だけで $10^{22}-332\,224$ 枚の配置を確認できる。

## 6. 切り口で失う面積

領域の面積から置いた枚数を引いた値を損失と呼ぶ。$s\ge T\chi$ とする。$x,y\ge0$ で上辺の下、$x+Ty=s$ の左側の面積は

$$
 \mathcal A(s,T)=\frac{r(s)^2}{2zd}-\frac{\chi^2}{2z}
       =\chi s-\frac{T\chi^2}{2}+\frac{z(s-T\chi)^2}{2d} .
$$

である。高さ $r(s)/d$ まで横幅を積分すればよい。補助の切片が $L$ を越えるときは台形を右へ延長して使う。

### 直線で切る場合

$s'=s+P+c'$、$c'\ge c$、$\widehat\kappa=T-T'\ge\kappa$ とする。$d'=1+zT'$、$e_1=r(s')-Md'$ と書き、$r(s)=Md+w+\eta-Mqd$ を代入すると

$$
 \begin{aligned}
 U&=\mathcal A(s',T')-\mathcal A(s,T)-MP\\
 &=Mc'+\frac{\widehat\kappa M^2}{2}
    +\frac{e_1^2}{2zd'}-\frac{(w+\eta-Mqd)^2}{2zd}\\
 &\le Mc'+\frac{(\widehat\kappa-\kappa)M^2}{2}
      +\frac{Mq}{z}(w+\eta)+\frac{e_1^2}{2z} .
 \end{aligned}\tag{13}
$$

となる。$\kappa=q^2d/z$ で二次の項が消える。第3節の二組では $c'=c$、$\widehat\kappa=\kappa$ である。(10) で $\delta_b=0$、$a'd'\le1$ のとき、最近整数への丸めにより、最後に採用しなかった一歩も含め $|e_1|\le a'd'/2+z\le1/2+z$ となる。いずれの場合も次の等式が成り立つ。

$$
 z(s'-s)=Mqd-Mz\widehat\kappa+e_1-w-\eta .\tag{14}
$$

### 折れ線で切る場合

$P\le MZ$ なら $Y\ge J=P/Z$ なので、$x+Ty=V$ と (4) の折れ線の間の三角形は上辺以下にある。面積 $\kappa J^2/2$ を引き、$z(P\lambda)^2/d=\kappa J^2$ を使うと

$$
 \begin{aligned}
 U_{\rm bend}&=\mathcal A(V,T)-\mathcal A(s,T)-MP-\kappa J^2/2\\
 &=(Ma+qJ)c+(P\lambda+c)(w+\eta)/d+zc^2/(2d)\\
 &\le Mc+(P\lambda+c)(w+\eta)/d+zc^2/2 .
 \end{aligned}\tag{15}
$$

が成り立つ。第4節で列数が $\lfloor MZ\rfloor$ に制限される場合、採用しなかった切り口に (14) を使う。$Mqd/z-MZ=M\kappa$ なので

$$
 L-e\le D_r+1+M\kappa+(1/2+z)/z .
$$

を得る。残りの幅で決まる場合は最初の二項で足りる。水平な行で閉じる場合も $MZ\lambda=Mqd/z$ を使うと $0\le r_0=L-v\le\lambda+(1/2+z)/z$ となる。

### 水平な行で閉じるときの両端の損失

底辺 $b_0$、高さ $\sigma_0 b_0$ の直角三角形で、正整数 $i$ に対して長さ $b_0-i/\sigma_0$ の行を正の間だけ取る。切り下げ前の和は

$$
 \frac{\sigma_0 b_0^2}{2}-\frac{b_0}{2}
       +\frac{\{\sigma_0 b_0\}(1-\{\sigma_0 b_0\})}{2\sigma_0} ,
$$

で、中括弧は小数部分を表す。切り下げで失う面積は高々 $\sigma_0 b_0$ なので、損失は $(1/2+\sigma_0)b_0$ 以下である。折れ線で閉じる場合、左右の三角形の底辺は $s_0-T_0\chi$ と $L-V+TY$、傾きは $z/(1+zT_0)$ と $z$ である。

水平な行で閉じる場合には $d_l=s_0-T_0\chi$、$b_0=r_0+TY$ として次を使う。

$$
 \begin{aligned}
 U_l&\le\chi+d_l+T_0(\chi+1)+zd_l^2/2,\\
 U_r&\le Mq(w+\eta)/z+(\lambda-1)(P+H)\\
    &\quad +(1+2T)Y+r_0+\{1/2+z(1+T)\}b_0 .
 \end{aligned}\tag{16}
$$

左は $\mathcal A(s_0,T_0)$ から $\lfloor\chi\rfloor$ 行を引き、各行の切り下げの損失を 1 で抑える。右は最後の切り口から $v$ の切り口までの面積が $MP+P\lambda(w+\eta)/d+\kappa J^2/2$、その先が $r_0Y+TY^2/2+zb_0^2/2$ である。(11) の切り下げ前の合計は

$$
 MP+r_0H+TH(H-1)/2+(\lambda-1)\sum_{j<H}(P-W_j) .
$$

である。$Y=Ma+qJ+(w+\eta)/d\ge J$ なので、最後の和は $P^2/(2Z)-P-H$ 以上である。実際 $\max(0,P-Zx)$ の積分と右端の和の差が高々 $P$ で、$W_j$ の加算分でさらに高々 $H$ を失う。これで $\kappa J^2/2$ の項が消える。切り下げで失うのは高々 $H$、また $0\le Y-H<1$ である。右上の行の長さは $i=1$ から始めて切り下げ前に少なくとも $b_0-T-i/z$ となる。底辺 $\max(0,b_0-T)$ に三角形の評価を使い、底辺を縮めた面積に $zTb_0$ を加えると (16) が従う。

## 7. ブロックを続けて置くときの評価

この節では (10) を繰り返さずに損失を評価する。丸めの補正 $\delta_b$ は 0 とする。表の各行について $n\ge n_0$ と次の条件を仮定する。

$$
 x\le X=zn^2\le X_+,\quad A\le\chi/n^p\le B,\quad
 L/n^{p+1}\le E,\qquad 0\le D_l,D_r\le Dn^p .
$$

初めの角度は $t=\alpha/n$ で定める。外側は正の同じ幅を両側に空け、折れ線で閉じる。ほかは水平な行で閉じる。$W_*$ は以下で定義する傾きの逆数の上限である。証明中の有限小数は有理数を表す。

| 領域 | $n_0$ | $p$ | $[x,X_+]$ | $[A,B]$ | $E$ | $\alpha$ | $W_*$ | $D$ |
|---|---:|---:|---|---|---:|---:|---:|---:|
| 外側 | 1764 | 3 | $[1.99,2.001]$ | $[.625,.626]$ | .501 | 1.5 | .76 | $1/84$ |
| 上下 | 1764 | 3 | $[1.99,2.001]$ | $[.00999,.01]$ | .00115 | 2.5 | .28 | 0 |
| 外側の左 | 42 | 5 | $[3,3.001]$ | $[.5,.514]$ | .626 | 1.3 | 1.25 | 0 |
| 外側の右 | 42 | 5 | $[1.34,1.39]$ | $[.5,.555]$ | .63 | 1.3 | 1.27 | 0 |
| 隙間の内側 | 42 | 5 | $[1.45,2.31]$ | $[1.5,1.62]$ | 2.01 | 1.3 | 1.35 | 0 |

### 各切り口で保たれる条件

$\epsilon=1/n_0$、$\theta=nT$、$\omega=1/\theta$、$f=n^2q=\theta^2/(\lambda(\lambda+1))$、$b_*=M/n^p$ と置く。初めの $\omega$ は $[w_0,w_1]$ にある。定数を次で定める。

$$
 \begin{gathered}
 w_0=\frac{1-\alpha^2\epsilon^2}{2\alpha},\quad
 w_1=\frac1{2\alpha},\quad \theta_-=\frac1{W_*},\quad\theta_+=\frac1{w_0},\\
 \Lambda=1+\theta_+^2\epsilon^2/2,\quad g=\Lambda(\Lambda+1),\quad
 f_-=\theta_-^2/g,\quad f_+=\theta_+^2/2,\\
 d_+=1+X_+\theta_+\epsilon^3,\qquad
 B_*=\frac{B+X_+E\epsilon}{1-f_+\epsilon^2}.
 \end{gathered}
$$

$w_0\le\omega\le W_*$ を仮定する。$\lambda\le\Lambda$、$f_-\le f\le f_+$、$d\le d_+$ となり、$s\le L$ なら $Ma\le r(s)$ から $b_*\le B_*$ である。初めの切り口では $1-qd=a-qzT>0$ を使う。第4節の二つの切り上げから

$$
 \begin{aligned}
 M_0-\chi&\le \frac{B f_+d_++X_+D}{1-f_+d_+\epsilon^2}\,n^{p-2}+1,\\
 \frac{s_0-T_0\chi-D_l}{n^2}&\le
 G_*=\frac1x+\epsilon^{12}
 +\theta_+\left(\frac{B f_+d_++X_+D}{1-f_+d_+\epsilon^2}
                 \epsilon^{5-p}+\epsilon^3\right).
 \end{aligned}\tag{17}
$$

を得る。実際 $s_0-M_0T_0-D_l<1/z+1/Q$ である。初めの切り口まで届かない短い台形にもこの評価が使える。

$0\le t\le\alpha\epsilon<1/4$ で $2t/(1-t^2)$ の導関数は 3 未満である。$G'=n^2\widehat\kappa$ とすると、試す角度について

$$
 \begin{gathered}
 \frac{f^2d}{X}\le G'<\frac{f^2d}{X}+\frac3{n^8},\\
 \frac{\widehat\kappa}{T}
 \le R_*=\epsilon\left(\frac{\theta_+^3d_+}{4x}+
                      \frac{3\epsilon^8}{\theta_-}\right)<1 .
 \end{gathered}\tag{18}
$$

となる。最後の上界は $(\kappa+3/Q)/T$ にも使えるので、正の格子点を選べる。[有理数の検算](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/check.py) で各行について

$$
 (1-R_*)\theta_->gX_+\epsilon,\qquad
 A((1-R_*)\theta_-)^2/g>\theta_+\epsilon^{p-1}.
$$

を確認する。従って $T'>z$、$q'>zT'$、$\chi q'>u'$ が初めの角度も含めて成立する。よって $a'd'\le1$、$M_0\ge\chi$ であり、$Mq'd'\ge w'$ より $M'\ge M$、従って $b_*\ge A$ となる。最後に採用しない一歩についても、切片が収まると仮定せずにこの評価が使える。

### 一歩の長さと傾きの逆数

$\nu=z(s'-s)/(Mqd)$、$\delta=1/2+X_+\epsilon^2$ と置く。(14) より $\nu=1-z\widehat\kappa/(qd)+(e_1-w-\eta)/(Mqd)$ である。$z\kappa/(qd)=q$ から

$$
 \begin{aligned}
 \nu_-&=1-f_+\epsilon^2
 -\frac{(\delta+\theta_+\epsilon+X_+\epsilon^2)\epsilon^{p-2}}{A f_-}
 -\frac{3X_+\epsilon^{10}}{f_-},\\
 \nu_+&=1+\frac{\delta\epsilon^{p-2}}{A f_-},
 \qquad 0<\nu_-\le\nu\le\nu_+ .
 \end{aligned}
$$

を得る。$A f_-\nu_-/X_+>\epsilon^p$ と $c_Q<1$ を確認すると $s'-s>1$、$P\ge1$ となる。$s'\le L-D_r$ のとき、$s'-s\ge A n^p\theta^2\nu_-/(gX_+)$、$M'T'\le B_*n^{p-1}\theta$ と $A\theta_-\nu_->B_*gX_+\epsilon$ より $s'\ge M'T'$ が従う。

距離を $\xi_0=(s-s_0)/n^{p+1}$ で測る。一歩の長さは $\Delta\xi_0\le S_*=B_*f_+d_+\nu_+\epsilon/x$ で、$\omega$ の変化率は

$$
 \begin{aligned}
 r_-&\le\frac{\Delta\omega}{\Delta\xi_0}
 =\frac{G'X/(f^2d)}{b_*\lambda(\lambda+1)\nu(1-\widehat\kappa/T)}
 \le r_+,\\
 r_-&=\frac1{B_*g\nu_+},\qquad
 r_+=\frac{1+3X_+\epsilon^8/f_-^2}{2A\nu_-(1-R_*)}.
 \end{aligned}\tag{19}
$$

である。全五行で $V_*=w_1+r_+E<W_*$ が成り立つ。仮定した範囲から初めて外れる切り口を採用したとすると、その点でも $\omega\le V_*$ となり矛盾する。これで帰納法が閉じる。水平な行で閉じる場合は $J\le M$、$w+\eta<1$ から $Y<M+1$ となる。従って $H\le M$、$H\ge\lfloor J\rfloor$ で、$s\ge MT\ge T\chi$ から $v\ge TY$ である。

### 損失の和

(13) を $n^p\Delta\xi_0=(s'-s)/n$ で割る。$c_Q\le T+T^2/2+1/Q$、$w+\eta\le u+zq$ と (18) から次を得る。

$$
 \begin{aligned}
 U/(n^p\Delta\xi_0)&\le F_*(\omega),\\
 \nu_- F_*(\omega)&=X_+g\omega+1/\omega+
      \frac{\delta^2g\epsilon^{p-3}}{2A}\omega^2\\
 &\quad +X_+g\epsilon/2+X_+\epsilon^9/f_-+
 X_+f_+\epsilon^3+\frac{3B_*X_+\epsilon^{9-p}}{2f_-} .
 \end{aligned}\tag{20}
$$

初めの二項は $Mc_Q$ と $Mq(w+\eta)/z$ から、第三項は次の高さの丸めから来る。凸性より $F_{\max}=\max(F_*(w_0),F_*(V_*))$ が全体の上界である。中間ブロックの損失の和を $n^p$ で割った値は $F_{\max}L/n^{p+1}$ 以下になる。

外側ではもう少し細かく評価する。$\xi_0$ の一歩の中の任意の点 $y$ について、始点の $\omega$ は $w_0+r_-(y-S_*)$ と $w_1+r_+y$ の間にある。前者は正である。両端の $F_*$ の大きい方を $B(y)$ とすると、これは $y$ の凸関数である。従って正規化した損失は次で抑えられる。

$$
 \int_0^E B(y)\,dy
 \le \frac{E}{8}\left(B(0)+2\sum_{i=1}^3B(iE/4)+B(E)\right)<2.127 .
$$

余白を空けない行では、(16) を $n^p$ で割って次を代入する。

$$
 \begin{gathered}
 d_l/n^2\le G_*,\quad r_0/n^2\le\Lambda\epsilon^2+\delta/x,\quad
 P/n^p\le B_* f_+d_+/x,\\
 H\le Y\le n^p Y_*,\qquad
 Y_*=B_*+(\theta_+\epsilon+X_+\epsilon^2)\epsilon^p .
 \end{gathered}
$$

最初の切り口が入らなければ、軸に平行な列だけで損失は $\chi+(1+2z)L$ 以下になる。各列の上辺を積分し、切り下げに 1、最後の幅 1 未満の帯にその面積を見込めばよい。この場合は $L\le T_0\chi+G_* n^2$ を使う。表の上界はこの場合も含む。

| 領域 | $F_{\max}$ の上限 | 両端の損失を $n^p$ で割った上限 |
|---|---:|---:|
| 上下 | 6.834 | .02093 |
| 外側の左 | 7.281 | 1.236 |
| 外側の右 | 3.97 | 1.36 |
| 隙間の内側 | 6.11 | 4 |

[有理数による計算](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/check.py) では丸める前の値を使う。特に上下の各台形は合計 $.029$ 未満、外側の左は $5.794$ 未満となる。[計算結果](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/result.json) は上界を切り上げて表示する。

## 8. 残りの全整数に共通のパラメーター

$K>2^{92}$ とする。この節の $n$ は小さい方の縮尺である。次のように選ぶ。

$$
 n=\left\lceil\sqrt{.61K^{1/8}}\right\rceil,\qquad h=n^2,\qquad
 b=\lceil h\sqrt{K/2}\rceil,\quad v=h^2 .
$$

$n\ge42$ である。$y_*=1/42$、$e_*=1/1764$、$r=h/K^{1/8}$、$\beta=b/h^5$ と置く。切り上げから次を得る。

$$
 \begin{gathered}
 .61\le r\le .61/(1-y_*)^2<.641,\\
 4.18<1/(\sqrt2\,r^4)\le\beta<1/(\sqrt2\,r^4)+e_*^5<5.11 .
 \end{gathered}
$$

(6) で $D_l=D_r=.625h^3$、$F=2h^3$ とする。外側は第7節の表の一行目を縮尺 $h$ で使い、両側に $n^5/2$ ずつ空ける。各列の端にできる三台形には表の外側の左と右を縮尺 $n$ で使う。隙間では $G=.01h^3$ とし、上下は表の上下の行を縮尺 $h$ で使う。

### 接触条件で二組目の切片を選ぶ

(8) の中央の台形は長さ $L=H-2G$、傾き $\zeta$、初めの高さ $\chi_m=W_m-\zeta(H-G)$ である。$t_m=1.15/h$ の一組を置き、両側に $D=1.5n^5$ ずつ空ける。第2節の各量に添字 $m$ を付ける。$\Delta=0$ での値を $\chi_m^0$ とすると

$$
 \chi_m=\chi_m^0+\sigma_m\Delta,\qquad
 \sigma_m=\frac1{a+u\tau}-\frac{\zeta z}{a+zu} .
$$

となる。$g_m=1-q_m d_m$ と置いて

$$
 \begin{aligned}
 M&=\left\lceil\frac{\chi_m^0+\zeta D-w_m}{g_m}\right\rceil,\qquad
 \Delta=\frac{Mg_m+w_m-\zeta D-\chi_m^0}{\sigma_m},\\
 s_m&=D+MT_m,\qquad P=\lfloor L-D-s_m-c_m\rfloor .
 \end{aligned}\tag{21}
$$

とする。以下で $\sigma_m>1/2$、$0<g_m\le1$、$1\le P\le MZ_m$ を示す。従って $0\le\Delta<2$ である。特に $\chi_m+\zeta s_m=Ma_m d_m+w_m$ が等号で成立し、(15) の $P\lambda_m+c_m$ に掛かるのは $w_m$ だけとなる。折れ線で閉じ、残る三台形には隙間の内側の行を縮尺 $n$ で使う。

### 帯の端の寸法

$t_b$ の式から $2/b\le z\le2/b+8/b^3$、$2/b^2\le1/\gamma-1\le2/b^2+10/b^4$ を得る。(5) で $2D_0=S/\gamma-\ell+b\sigma+\sigma z$ である。$2-6/b^4<b\sigma\le2$、$K/b^2\le2/h^2$ なので $1<D_0\le1+K/b^2+12/b^2$ となる。(6) に $q=2/(h^4+1)$、$T=2h^2/(h^4-1)$ を使うと

$$
 \begin{gathered}
 |m-h^4/2|<10h^2,\qquad 1<m-\chi<1+3/h^2,\\
 0\le\eta_1\le\eta_2<3/h^4,\qquad (m+1)q\le1+6/h^2 .
 \end{gathered}\tag{22}
$$

となる。実際 $m$ の分母は $q$ と $q+4/b^2$ の間、分子は $1-11/h^2$ と $1+4/h^2+12/b^2$ の間にある。$m$ の評価から $R>10$ となるので、第3節の $2(m-\chi)$ の式から下限が出る。一組目の余裕は分母より小さく、$\eta_2=\eta_1+z\Delta$ である。

以上から $0<\chi<\ell$、$s_2\ge(m+1)T$、$I,J>0$、$e_2\ge\tau L_r$ を得る。実際 $|a/z+u-b/2|<8h$、$T\chi<2h^2$、$e_2>b/2$ である。また $0<\kappa<14/h^3$ となる。外側の右の台形では $L_r-\chi=z(e_2-\tau\chi)/(1+z\tau)<3$、左の長さは $\chi$ である。両方の寸法は次を満たす。

$$
 .625\le\chi'/h^3<.626,\quad 1.99<z'h^2<2.001,\quad
 .499<L'/h^4<.501 .
$$

(8) では $u_*=2+3e_*^4$ として次を得る。

$$
 \begin{gathered}
 8.34<\zeta h^3<10.24,\quad
 1.99<S_m h^2<T h^2\le u_*,\quad .499<H/h^4<.501,\\
 1.999< W_m/h^3,\ X_b/h^3,\ X_t/h^3,\ \chi_m/h^3<2.001 .
 \end{gathered}\tag{23}
$$

最後の上下限は四つすべてに適用する。最初の評価は $\zeta=a^2q^2(1+zT)/(z(1-au\kappa))$ へ $q,T,z$ を代入して $|\zeta h^3-2\beta|<100/h^4$ とすればよい。また $S_m=T-z(1+T^2)/(1+zT)$、$|\chi+zs_2-m|<3$、$|a+zu-1|<3/h^4$ である。$F\le s_2-e<F+3$ と $1\le a+u\tau\le1+3/h^4$ から $2(1-3/h^4)\le W_m/h^3<2+3/h^3$ を得る。他の幅ではここから高々 $\zeta(H+S_mW_m)<7h$ を引く。これらはまず $\Delta=0$ で成立し、$0\le\Delta<2$ の全域で成立する。$\sigma_m>1/2$ も直ちに従う。上下の台形の $\chi'/h^3$ は $.01-u_*\,2.001e_*^2>.00999$ と $.01$ の間、$L'/h^4<2.001e_*<.00115$ である。特に $G\ge TX_b$、$G<H/2$ となる。

### 接触させた一組の幅と高さ

中央の台形では $j=1.15$、$x=8.34$、$X=10.24$、$p_-=1.999$、$p_+=2.001$、$B=1.5$ とし、次の定数を使う。

$$
 \begin{gathered}
 \theta=\frac{2j}{1-j^2e_*^2},\quad
 \Lambda=1+\theta^2 e_*^2/2,\quad
 f_-=\frac{2j^2}{1+j^2e_*^2},\quad f_+=2j^2,\quad d_+=1+X\theta e_*^4,\\
 k_-=\frac{f_-^2}{X},\qquad k_+=\frac{f_+^2d_+}{x}.
 \end{gathered}
$$

すると $2j\le hT_m\le\theta$、$f_-\le h^2q_m\le f_+$、$\lambda_m\le\Lambda$、$1\le d_m\le d_+$、$k_-\le h\kappa_m\le k_+$ である。特に $2j-k_+>1.45$、$\theta<2.31$、$\zeta<T_m<1$、$g_m>.99$ となり、$\Delta$ の評価が確定する。さらに $p_- f_->\theta e_*^2$ より $\chi_m q_m>w_m$、従って (21) と接触の等式から $M\ge\chi_m$ である。$c_+=\theta e_*+\Lambda-1$ として

$$
 \begin{aligned}
 M_+&=\frac{p_++XB y_*e_*^3}{1-f_+d_+ e_*^2}+e_*^3,\\
 P_-&=.499-(.02+2B y_*+M_+\theta e_*)e_*-(1+c_+)e_*^4 .
 \end{aligned}
$$

と置く。これらはそれぞれ $M/h^3$ の上限と $P/h^4$ の下限である。特に $P_->.498$ となる。折れ点の高さ $J_m=P/Z_m$ は次の範囲に入る。

$$
 0<\frac{xP_-}{f_+d_+}\le\frac{J_m}{h^3}
 \le\frac{.501X\Lambda}{f_-}<1.940<p_- .
$$

従って $1\le P\le MZ_m$ である。$V_m=s_m+\lambda_m P+c_m$ とすると

$$
 J_m\le Y_m=\frac{\chi_m+\zeta V_m}{d_m}
 =Ma_m+q_m J_m+\frac{w_m+\zeta c_m}{d_m}
 \le (M_++e_*^3)h^3<2.003h^3 .
$$

となる。特に $V_m\ge T_mY_m$ である。これで折れ線の条件がすべて確認できた。これらの寸法は $1/h$ のべきで割り、[区間演算](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/RANGES.md) でも検査した。(6) の丸め誤差の全範囲と $0\le\Delta<2$ のすべてを含めた。

## 9. 損失の合計

以下は **一端** の損失である。主要な二項を除き $h^3$ を単位とする。

### 初めの二組

一端の面積は $\chi W+zW^2/2$ である。(5) と $W=b-\epsilon$ より、$mb$ からこの面積を引くと高々 $K/b+12/b+(m+2)\epsilon$ となる。後ろの二項の和は $1/2$ 未満である。外側の台形の先にある小さな三角形は二つとも空ける。底辺はそれぞれ $(1+.625)h^3$ 以下、面積の和は $(1+.625)^2h$ 以下である。

二組に (13) を適用すると、それぞれの $e_1$ は

$$
 -(m-\chi)+z(e-m\tau),\qquad
 -(m-\chi)-1+z(e_2-(m+1)\tau).
$$

となる。絶対値はそれぞれ $22/h^2$ と $20.625/h^2$ 以下である。一組目では $e=D_l+mT+a/z+u-F-\delta_1$、$0\le\delta_1<1$ を代入し、二組目では $W-D_r-1<e_2\le W-D_r$ を使う。(22)、$\kappa<14/h^3$、$2\le zb\le2+8/b^2$ から両方の評価を得る。また $w+\eta_i\le2/h^2+3/h^4$ なので、二つの $Mq(w+\eta_i)/z$ の和は高々 $2b/h^2+60b/h^4$ である。

$K/b+2b/h^2$ を除き、さらに $b$ の切り上げに伴う $2/h^2$ を加えると、$h^3$ を単位として次の上界を得る。

$$
 \begin{aligned}
 &2(.5+20e_*^2)(u_*e_*+3e_*^3)+60(5.11)e_*^2\\
 &\quad +\frac{5.11}4(22^2+20.625^2)e_*^2+1.625^2e_*^2+e_*^3
 <.002 .
 \end{aligned}\tag{24}
$$

### 外側の台形一つ

第7節の外側の行の定数を使う。最初の位置は $s_0/h^4\le I_*=(D+\theta_+B e_*+G_* e_*)e_*$ である。$I_*+De_*<.499$ なので最初の切り口が収まる。採用しない最後の一歩も長さは正規化して高々 $S_*$ である。(19) から

$$
 .73<w_{\rm last}=w_0+r_-(.499-S_*-I_*-De_*)\le\omega_{\rm end}
 \le V_*<.736 .
$$

を得る。$(1-R_*)/V_*>1.34$ なので、右の二つの傾きに $n^2=h$ を掛けると $[1.34,1.39]$ に入る。左の傾きに $h$ を掛けると $[3,3.001]$ に入る。また $w+\eta+zc\le u+z(q+c)\le T+z$ なので、(11) の後の式から $Y/h^3\le Y_*<.63$ である。$s\ge MT$、$M\ge\chi$、$V\ge s$ から $V\ge TY$ となる。右の二つの長さの和は $Y$ である。

新たな三台形の初めの高さは $n^5/2$ 以上である。左は (17)、右は第6節の $L-e$ の評価に高々 $TY$ を加える。上の三角形の底辺にも同じ上界が使える。$n^5$ で割った上界は

$$
 \begin{aligned}
 B_l&=.5+G_*/42<.514,\\
 B_r&=.5+\left(e_*^2+\delta/x+e_*B_*f_+^2d_+/x+
                      Y_*/w_{\rm last}\right)/42<.555 .
 \end{aligned}
$$

である。これで表の外側の左と右の条件が成立する。最後のブロックは (15) に $P\lambda/d\le Mq/z$、$c\le\theta_+e_*+f_+e_*^2$、$w+\eta\le\theta_+e_*+X_+e_*^2$ を使うと $.004$ 未満である。三角形の係数は $.501$ 未満なので、外側の台形一つの損失は次で抑えられる。

$$
 2.127+.004+\frac{5.794+3.97(.63)+2(1.36)+.501(1.07)}{42}<2.408 .
$$

### 隙間と四つの端の合計

上下の台形はそれぞれ $.029$ 未満、(9) の切り捨ては高々 $10.24(.01+u_*\,2.001e_*^2)^2<.002$ である。第8節末の記号を使うと、接触させたブロックは $\eta=0$ の (15) から

$$
 M_+c_++(.501\Lambda+c_+e_*^4)\theta+Xe_*^6c_+^2/2<1.155 .
$$

で抑えられる。残る三台形の傾きは $[1.45,2.31]/n^2$ に入る。長さを $n^6$ で割るとそれぞれ $2.01$ 以下、合計は高々 $2.001+2.003<4.01$ である。初めの高さを $n^5$ で割ると、下限は $B=1.5$、上限は左で $B+(M_+-p_-)\theta y_*<1.501$、右で $B+y_*^5+2.003\theta y_*<1.62$ となる。これは $s_m-T_m\chi_m=D+(M-\chi_m)T_m$ と、$e_m=s_m+P+c_m$ としたときの $D\le L-e_m<D+1$ から従う。三角形を二つとも係数 $.501$ で加えると、残る損失は次で抑えられる。

$$
 (4.01\cdot6.11+3\cdot4+.501\cdot3.13)/42<.907 .
$$

正規化した上界の和は $.002+2(2.408)+2(.029)+.002+1.155+.907=6.94$ である。最後に $K/b+2b/h^2\le2\sqrt{2K}/h+2/h^2$ とし、末項は (24) に含めてある。四端について足すと

$$
 C/K^{3/8}\le4\left(2\sqrt2/r+6.94r^3\right)<24.962 .\tag{25}
$$

を得る。右辺は $r>0$ で凸なので、$2\sqrt2<2.82843$ を使って $.61$ と $.641$ で評価すればよい。第5節と合わせて定理1が従う。

### 枚数を求める計算量

第8節のパラメーターでは (25) の保証枚数は定数回の整数の根の計算と四則演算で求まる。実際の配置を数える場合、(10) で切り口を試す回数は $O(K^{1/8})$ である。第7節より局所的な縮尺で $s'-s\ge c_0 n^p$、$c_0=A f_-\nu_-/X_+>0$ であり、$L\le E n^{p+1}$ だから、一つの列の連なりで試すのは $1+En/c_0$ 回以下である。連なりの本数は $K$ によらず有界で、用いる最大の縮尺は $h=O(K^{1/8})$ である。これは切り口を試す回数であり、ビット計算量は別にかかる。各端の (11) に現れる床の和は行を列挙せずユークリッドの互除法で計算できる。

## 10. 先頭の係数

ここから定理2を証明する。縮尺を変え、初めの二組のほかには外側の二台形だけが主要項に寄与するようにする。

$$
 \begin{gathered}
 \rho=(\sqrt2/6)^{1/4},\qquad i=\left\lceil(\rho K^{1/8})^{1/10}\right\rceil,
 \quad h=i^{10},\quad b=\lceil h\sqrt{K/2}\rceil,\quad v=h^2,\\
 A=h^{1/5},\qquad D_l=D_r=Ah^3,\qquad F=2h^{17/5}.
 \end{gathered}
$$

とする。$r=h/K^{1/8}=\rho+O(h^{-1/10})$、$b/h^5\to3$ である。10乗にしたので以下の縮尺は整数、各半角の正接は有理数となる。(22) と同様に $m=h^4/2+O(Ah^2)$、$m-\chi=1+O(h^{-2})$、$(m+1)q\le1+O(h^{-2})$ を得る。最後の上界には (6) の負の項 $-zD_l$ を落とす。$I,J$ はともに $b/2$ と漸近的に等しい。(13) の二つの $e_1$ は $O((A+h^{2/5})/h^2)$ である。(24) と同じ計算で、初めの二組、$mb$ と端の面積の差、使わない二つの三角形の寄与は次で抑えられる。

$$
 K/b+2b/h^2+O\!\left(h^2+h(A+h^{2/5})^2\right).
$$

### 外側の二台形

各台形の記号で $zh^2=2+O(1/h)$、$\chi=Ah^3+O(1)$、$L/h^4=1/2+O(A/h^2)$ となる。縮尺 $h$、初めの半角の正接 $1/h$、両側の余白 $Ah^{5/2}$ を使い、折れ線で閉じる。初めの切片は $Ah^{5/2}+O(Ah^2)$ である。

$\omega=1/(hT)$ が $[1/3,1]$ にある間、$p=3$ とした (18)～(20) の導出で $b_*=A+O(1/h)$、$f=\theta^2/2+O(h^{-2})$、$\widehat\kappa/T=O(1/h)$、$\nu=1+O(1/h)$ となる。実際 $M\ge\chi$、$Ma\le r(s)$ で $Mq$ は $Ah$ と同じオーダーである。一歩の長さは $Ah^3$ と同じオーダーであり、$M'T'=O(Ah^2)$ より大きい。(19) より $\omega$ の変化率は $O(1/A)$、一歩の変化は $O(1/h)$ である。初めが $1/2+O(h^{-2})$ なので、初めてこの範囲を出る一歩でも終点は $1/2+O(1/A)$ となり、十分大きい $h$ で矛盾する。従って (20) より

$$
 F_*(\omega)=4\omega+1/\omega+O(1/A)=4+O(1/A).
$$

となる。最後の一組は (15) により $O(Ah^2)$ である。小さい三台形の初めの高さは $Ah^{5/2}+O(Ah^2)$、傾きは $(2+O(1/A))/h$、長さは高々 $(1+o(1))Ah^3$ である。ここでは (15) の後の $L-e$ の評価と $TY=O(Ah^2)$ を使った。縮尺 $n=\sqrt h$、初めの半角の正接 $1/n$ で埋め、水平な行で閉じる。

$p=5$、$\omega\in[1/3,3]$ とすると $b_*=A(1+O(1/n))$、$\nu=1+O(n^{-2})$、$\widehat\kappa/T=O(1/n)$ となる。一歩の長さは $An^5$ と同じオーダーで $M'T'=O(An^4)$ である。(19) の変化率は $(1+O(1/n))/(2A)$、距離は高々 $(1+o(1))A$ なので、初めて範囲を外れる一歩を考えると同様に $\omega\le1+o(1)$ となる。(20) は有界であり、(16) では $d_l=O(An^2)$、$r_0=O(n^2)$、$P,Y=O(An^5)$、$A=n^{2/5}$ である。初めの切り口が入らなければ $L=O(An^4)$ なので軸に平行な列で足りる。小さい三台形とその上の三角形の合計は $O(Ah^{5/2})$ となり、外側の台形一つの損失は次で抑えられる。

$$
 2h^3+O(h^3/A+Ah^{5/2})=2h^3+O(h^{14/5}).
$$

### 中央とその内側の三台形

(8) で $\zeta h^3\to6$、$H\sim h^4/2$、$W_m\sim2h^{17/5}$ である。$G=h^{14/5}$ とすると $TW_m=O(h^{7/5})=o(G)$ となり、(9) は $O(h^{13/5})$ である。(21) で半角の正接を $h^{-6/5}$、$D=h^{14/5}$ とすると

$$
 \begin{gathered}
 T_m\sim2h^{-6/5},\quad \kappa_m\sim(2/3)h^{-9/5},\quad Z_m\sim h^{3/5}/3,\\
 M\sim2h^{17/5},\qquad P\sim h^4/2,\qquad P/Z_m\sim(3/2)h^{17/5}.
 \end{gathered}
$$

となる。特に $P/Z_m<M$、$0\le\Delta<2$、$T_mY_m=o(P)$ である。接触条件を満たす (15) は $O(Ph^{-6/5})=O(h^{14/5})$ である。両三角形の底辺は $O(h^{14/5})$ なので行を入れたときの損失も同じ上界に収まる。

残る三台形は縮尺 $n=h^{3/5}$、$p=14/3$ とすると、高さ $(1+o(1))n^p$、傾き $(2+o(1))/n^2$、長さは高々 $(2+o(1))n^{p+1}$ である。半角の正接 $1/n$ から始める。(18)～(20) の導出に $p$ の整数性は要らない。$\omega$ が $[1/3,3]$ の範囲では $b_*=1+o(1)$、$\nu=1+o(1)$ で、一歩は $n^p$ と同じオーダーである。(19) の変化率は $1/2+o(1)$、一歩の変化は $O(1/n)$ なので $\omega\le3/2+o(1)$ となる。(20) は有界で、$d_l,r_0=O(n^2)$、$P,Y=O(n^p)$ により (16) は $O(n^p)$ である。$L<s_0=O(n^{p-1}+n^2)$ なら軸に平行な列で足りる。どちらでも損失は $O(h^{14/5})$ である。

### 上下の二台形

上下はそれぞれ $L\sim2h^{17/5}$、$\chi\sim h^{14/5}$、$z\sim2h^{-2}$ である。$t=2h^{-7/10}$ で一組を使う。すると

$$
 T\sim4h^{-7/10},\quad q\sim8h^{-7/5},\quad
 \kappa\sim32h^{-4/5}=o(T),\qquad Z\sim4h^{3/5}.
$$

となる。$M=\lceil(\chi-w)/(a-qzT)\rceil$、$s=(\varrho(M)-\chi)/z$ を使う。$M\sim h^{14/5}$、$s=MT+O(1/z)=O(h^{21/10})$、$M-\chi=O(h^{7/5})$、$d_l=O(h^2)$ である。$MZ\sim4h^{17/5}>L$ なので水平な行で閉じるとき $P=\lfloor(L-s)/\lambda\rfloor$、$r_0<\lambda$ となる。(16) で $Mqw/z=O(h^{27/10})$、$(\lambda-1)P=O(h^2)$ であり、合計は $O(h^{14/5})$ である。

### 縮尺の最小化

四端を足すと

$$
 \begin{aligned}
 C&\le4(2\sqrt{2K}/h+4h^3)+O(h^{14/5})\\
  &=K^{3/8}\Phi(r)+O(K^{7/20}),\qquad
 \Phi(r)=4(2\sqrt2/r+4r^3).
 \end{aligned}
$$

となる。$\Phi'(\rho)=0$ なので、10乗根の丸めによる $\Phi$ の変化は $O(h^{-1/5})$ である。$\Phi(\rho)=64\rho^3$ より (2) が従う。個々の有限な $K$ に対する保証には先頭の係数だけでは足りない。

## 11. 同じ辺長で何枚増えるか

同じ整数 $K$ 未満という条件で数える。比較先の欠損を $C_{\rm ref}$ とすると、増加枚数は $\Delta N=C_{\rm ref}-C$ である。Evan Daniel（evand）による二つの比較先を使う。各 $K$ での最適性は主張しない。

### 既定の角度で全幅を調べる場合

[Daniel の角の配置](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction.py) は半角の正接に $1/b+10^{-12}$ を使う。$2\le b\le K-4$ での最大枚数を $N_E$ とする。[400 までの公開表](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction-table-15-400.txt) は全行で最大枚数とそれを与える最小の幅を再現した。400 を超える範囲は同じ規則を手元で延長した値である。

| $K$ | $N_E$ | $N$ | $N-N_E$ |
|---:|---:|---:|---:|
| 15 | 206 | 209 | 3 |
| 400 | 159,888 | 159,892 | 4 |
| 1,000 | 999,822 | 999,827 | 5 |
| 100,000 | 9,999,998,212 | 9,999,998,518 | 306 |
| 1,000,000 | 999,999,994,344 | 999,999,996,418 | 2,074 |

15 から 1,000 までの986個の整数で、増加枚数が 2、3、4、5 枚となる場合は順に 4、114、456、412 件である。[各辺長での枚数](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/small/comparison.csv) の差を異なる箱について合計すると 4,234 枚、うち 400 までは 1,576 枚である。

これらは個別の有限な構成である。[座標証明書](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/small/README.md) は単位正方形で敷き詰めた長方形とその平行移動を記述する。検査器は辺長、正規直交性、収容と分離軸を整数で調べる。平行移動した長方形の族の凸包だけで分離できない場合は族を分割する。従って最後の行も 1,663 組で検査できる。定理1の証明はこの表の配置に依存しない。

### 公開一般式で保証される枚数

$K\ge7$ では [Daniel の二つの上界](https://evand.github.io/square-packing/k2c/) から次の欠損が保証される。$K<300\,000$ では第一項だけを使う。

$$
 C_D=\min\left\{4\left\lceil\sqrt{2K-7}\right\rceil,\
 \left\lceil18.9K^{2/5}+35.7K^{1/5}+122\right\rceil\right\}.
$$

例えば $K=10^6$ では $C_D=5\,436$ であり、一般式からは $1\,854$ 枚増える。より大きい値では $K$ 自身で[パラメーターを再計算](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/comparisons.py)し、第5節の候補のうち条件を満たす最大枚数を使う。区間全体で保証した枚数を上回る場合がある。

| $K$ | $C_D$ | $C$ | $C_D-C$ |
|---:|---:|---:|---:|
| $10^{11}$ | 480,527 | 332,224 | 148,303 |
| $10^{12}$ | 1,201,599 | 784,108 | 417,491 |
| $10^{14}$ | 7,546,873 | 4,372,252 | 3,174,621 |
| $10^{16}$ | 47,531,357 | 24,312,320 | 23,219,037 |
| $10^{20}$ | 1,890,357,122 | 763,602,164 | 1,126,754,958 |
| $10^{24}$ | 75,244,507,875 | 24,062,739,936 | 51,181,767,939 |

例えば $K=10^{16}$ で今回の配置は $10^{32}-24\,312\,320$ 枚となる。最終列は公開一般式との比較である。既定の角度の補正を $10^{-12}$ に固定したまま $K$ を大きくした場合とは比較先が異なる。

## 再現方法

[計算付録](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/README.md) に有限範囲の区間表、その表を読まずに構成するプログラム、無限範囲の有理数の評価、個別の座標証明書を収録し、実行方法と照合用の合計を記した。ブロックの枚数は積で求める。等差数列の床の和はユークリッドの互除法で計算できるため、各行も一枚ずつ座標に展開する必要はない。

[配布ファイル](https://github.com/wand125/square-packing/releases/download/square-deficiency-v1/square-deficiency-v1.tar.gz) を展開し、`square-deficiency/` で次のコマンドを実行する。Python 3.10 以降の標準ライブラリだけでよい。

```
python3 -IS verify.py
python3 -IS construct.py 10000000000000000
```

一つ目は数値条件と証明書を検査する。二つ目は第11節の $10^{16}$ での枚数を再現する。$K>2^{92}$ では `construct.py` が保証される枚数を返し、`--count` を付けると実際の構成を数える。幾何の補題と漸近評価は本文で証明する。

## 参考文献

1. P. Erdős and R. L. Graham. [On packing squares with equal squares](https://mathweb.ucsd.edu/~ronspubs/75_06_squares.pdf). *Journal of Combinatorial Theory, Series A* **19** (1975), 119–123.
2. H. D. Bui. [Square packing with $O(x^{0.6})$ wasted area](https://arxiv.org/abs/2508.04603v2). arXiv:2508.04603v2, 2026.
3. S. Ryu. [Packing $k^2-c$ unit squares](https://github.com/squarepacker/k2-minus-c-upper/blob/v1.1/paper/paper.tex). An upper bound of order $k^{3/8}$ for the deficiency. Preprint v1.1, 10 October 2026.
4. H. Karakuş. [The cost of shrinking a perfectly tiled square](https://github.com/Hakkush-07/square-packing/blob/258736fca644fadeb8b562fccb0b3fea76d844e6/papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex). Manuscript and [Lean lower bound](https://github.com/Hakkush-07/square-packing/blob/258736fca644fadeb8b562fccb0b3fea76d844e6/SquarePacking/Deficiency.lean#L23), 2026.
5. E. Daniel. [Short of a Square](https://evand.github.io/square-packing/k2c/). Square Packing Atlas. [junction.py and the accompanying table](https://github.com/evand/square-packing/tree/412e53061de276471314532b26aeb777939f2f20/search/ryu) (`412e530`).
