# A superpolynomial lower bound for reading incidence

All logarithms are to base two. Consider the identity
$$
 X_iY_j+Z_jW_i=\delta_{ij}I_r,\qquad 1\le i,j\le m,
$$
with intermediate dimensions $R_+,R_-$ and total width $R=R_++R_-$. The minimum is [partial transpose rank](crossing-probes.tex#L95-L118) for two blocks. We allow the identity tensor to be in the Zariski closure of tensors of these widths over the algebraic closure. In particular this covers sums regular at zero with individual factors allowed Laurent poles. Every polynomial vanishing on the parametrized sums vanishes also on the special value. A total width bound allows only finitely many width pairs, so taking closures commutes with their union.

## The width bound

**Theorem 1.** Over any field put $a=\log m$, $b=\log r$, $L=\log(R/r)$. Along every such family with $m\to\infty$ and $L=o(a)$,
$$
 \boxed{\displaystyle b\ \ge\ (1-o(1))\frac{a^2}{2(\sqrt{2a}+L)}.}
$$
In particular $R=O(r)$ forces $\log r\ge (1/\sqrt8-o(1))(\log m)^{3/2}$. This rules out polynomial $r$ even for border decompositions. The [integral construction](crossing-probes.tex#L122-L140) gives $\log r=O((\log m)^2)$ at $R\le4r$.

The qualitative polynomial obstruction already follows from [Sra, Theorem 3.2](https://hexagonmath.org/pdf/2611.01066v1#page=5). Its Euclidean norm term is $\sqrt{a^2+b^2}$ with error $O(\sqrt{a+b})$. For $b=O(a)$ the gain over $b$ is linear in $a$. To keep a gain farther into the unbalanced range, we change the relative lengths of the two identity wires and estimate the transverse errors separately.

### A finite inequality

We use [OpenAI, Euclidean prices, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L35-L54) and [Sra, Lemma 2.1](https://hexagonmath.org/pdf/2611.01066v1#page=4). On a common finite set of planar sites the price of a network of independent identity wires is the sum of length times log dimension. A sum of two local restrictions costs at most the larger network price plus the mean width of the sites, here half the perimeter of the convex hull. The same inequality holds in the Zariski closure for fixed networks. In particular we need no continuity assumption about spectral points.

Take $0<x<1$, $0<y<u$ with $x+y/u\le1$ and write $s=\sqrt{x^2+y^2}$. Place the two $m$ indices at $\pm(1,0)$ and the two $r$ indices at $\pm(0,u)$. The first cut groups the two positive terminals together and the second reverses the $r$ pair. Use hubs at $\pm(x,y)$ for the first cut and $\pm(x,-y)$ for the second. All hubs are inside the terminal rhombus, so the common mean width is $2\sqrt{1+u^2}$.

In each network join every terminal to the hub on its side by a wire of its own dimension. Join the hubs by a wire of dimension $R_+$ or $R_-$ respectively. At each hub contract the three indices with the corresponding rank factor. A zero summand may be omitted. The two independent identity wires on the left below are the target. The price inequality gives
$$
 2a+2ub\ \le\
 2a\sqrt{(1-x)^2+y^2}+2b\sqrt{(u-y)^2+x^2}
       +2s\log R+2\sqrt{1+u^2}.
$$
We have $R\ge\max(m,r)$ by freezing either pair at equal indices and using closedness of the ordinary rank bound. In particular $L\ge0$. Using $\sqrt{v^2+w^2}\le v+w^2/(2v)$ for $v>0$ on both spokes and on $b s$ yields
$$
 ax\ \le\ \frac{ay^2}{2(1-x)}
     +\frac{b x^2}{2y}\left(1+\frac{y}{u-y}\right)
     +s L+\sqrt{1+u^2}. \tag{1}
$$
The term linear in $b y$ has canceled. The much larger dimension now pays for the small horizontal displacement only.

### Choosing the distances

Set
$$
 h=\sqrt{2a}+L,\qquad y=\sqrt{2/a},\qquad
 x=2yh/a,\qquad u=a^{-1/4}.
$$
As $a\to\infty$, $x/y=o(1)$ and $y/u=o(1)$, so the placement is admissible. Also $s=(1+o(1))y$ and $ay^2/2=1$. The left side of (1) is $2yh$. The terms on the right independent of the explicit factor $b$ sum to
$$
 2+o(1)+(1+o(1))yL=(1+o(1))yh .
$$
Thus $(1+o(1))b x^2/(2y)\ge(1-o(1))yh$. Substitution gives Theorem 1. The errors depend only on $a$ and $L/a$.

## Consequences for separated measurements

Work over $\mathbb Q$ in the [incidence chart](crossing-probes.tex#L490-L519) with $m$ homogeneous coordinates. Let a product $P(\alpha)B(x)$ of rational matrices of inner width $N$ have generic rank $H$, dropping by $g\ge\gamma N$ generically on $\alpha(x)=0$, for some fixed $\gamma>0$. Write $r_k$ for the multiplicity of the positive Smith order $k$ there and $r_*=\max_{k\ge1}r_k$. Put $A=\log(m-2)$.

**Corollary 2.** If $\lambda=\log(N/r_*)=o(A)$, then
$$
 \log N\ \ge\ \log r_*\ \ge\
 (1-o(1))\,\frac{A^2}{2(\sqrt{2A}+\lambda)}.
$$
In particular, if any nonzero maximal minor has numerator of degree at most $dH$ in the normal chart variable $z$, with $\log(1+d)=o(A)$, then
$$
 \log N\ \ge\
 (1-o(1))\,\frac{A^2}{2(\sqrt{2A}+\log(1+d))}.
$$

Indeed [the border extraction](crossing-probes.tex#L636-L675) has total width at most $N$ on $m-2$ by $r_*$ indices. Pad by zero columns and rows to width $N$ and apply Theorem 1. Under the degree hypothesis the sum of the positive orders is at most $dH$. At least half of them are at most $2d/\gamma$, so $r_*\ge\gamma^2 N/(4d)$, as in the [Smith order argument](crossing-probes.tex#L600-L613). This proves the second bound. The minor hypothesis follows for instance by clearing each row of $P$ with a common denominator and attaining degree at most $d$ in $z$ in that row. The two factors can be interchanged.

For fixed $d$ this disproves **all three** polynomial assertions in [Corollary 5.2 of Reading a point by rank](crossing-probes.tex#L615-L634). In particular the everywhere linear frames of that paper have $g\ge3D/4\ge3N/52$ at the stipulated thresholds and $N\le13D$. Every realization with those guarantees over $\mathbb Q$ therefore requires
$$
 N\ \ge\ 2^{(1/\sqrt8-o(1))(\log m)^{3/2}}.
$$
This applies before [forcing the matrix by five requests](forced-frames.tex#L70-L132). It requires neither equivariance nor preservation of the creation and annihilation operators separately. Joint compression of the two products cannot give polynomial size.

### What remains

For polynomial $N$ the positive orders must be dispersed. In fact $N/r_*\ge m^{\Omega(1)}$ by applying the first bound along any subsequence with $\lambda/A\to0$. This forces polynomially many distinct positive orders and polynomial average positive order from below. The [symmetric power example](crossing-probes.tex#L677-L723) shows why concentration cannot simply be assumed. The bound leaves open arbitrary rational presentations with dispersed orders, and five-request constructions without a separated rank measurement. For linear frames the remaining gap is between powers $3/2$ and $2$ of the logarithm.
