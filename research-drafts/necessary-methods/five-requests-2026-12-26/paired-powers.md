# Smaller preparations for tests chosen afterwards

## Five requests with a singly exponential rank bound

Use the [rational preparation model and uniform fraction theorem](uniform-slack.tex#L54-L101). Let $Z\subseteq\mathbb P^{v-1}$ be given by rational homogeneous equations of degrees at most $b$, with $v\ge2$. The analyst prepares once, subject to five requests, and can then be tested on any rational homogeneous equality of degree at most $d$, where $d\ge1$. The same preparation must answer all the tests. Write
$$
 m=\binom{v+d-1}{d},\qquad
 k=\text{least even integer at least }\max(8d,b),\qquad
 l=v\binom{v+k-2}{k-1}.
$$

**Theorem.** All conclusions of the uniform fraction theorem hold, including $\eta=10^{-20}$, separation, unique recovery and the $1/4,3/4$ thresholds. One can achieve
$$
                  \log N=O(m+\log l+\log(2+h_0))
$$
for the ambient rank, where $h_0$ is the prescribed minimum additive slack. There are again implementations of arbitrarily large rank. The size bound is for one implementation and concerns dimension only.

In particular, for **all later linear tests** on an unrestricted rational projective point and fixed $h_0$, this gives $N=\exp(O(v))$. The [previous symmetric power](uniform-slack.tex#L223-L249) uses $v^2$ variables already in this case and costs $\exp(\Theta(v^2))$ with the least admissible repetition size in its construction. For fixed $d$ and bounded defining degrees the new exponent is $O_d(v^d)$. There is a [matching exponential obstruction for the symmetric-power method](#what-a-single-symmetric-degree-can-read) in the linear case.

### Preparing both parities

Use $Q(x)=\sum x_i^2$. For each positive $i$ in $\{d,d-1\}$ take the list of all distinct monomials of degree $i$ in $x$, padded by zeros to obtain $Y_i\in V=\mathbb Q^m$. Each nonzero homogeneous $f$ of positive degree $a\le d$ is read by a nonzero rational row $\alpha$ on one of the two lists. Choose $i$ with $a\equiv i\bmod 2$ and use
$$
                       \alpha(Y_i)=Q(x)^{(i-a)/2}f(x).
$$
Thus the row has the required zero set on rational points. The use of two parities saves the increase to degree $2d$.

Take the least $L\ge128m$ such that $M=\dim\operatorname{Sym}^L V=\binom{L+m-1}{m-1}\ge l^2$. Then $\log M=O(m+\log l)$, since the initial value is at most $2^{129m}$ and each further step increases the dimension by a factor below two. Take the least $n=2^a+1\ge M$ and the [same field and trace certificates](uniform-slack.tex#L122-L215), with $F_0=\mathbb Q(\mathrm i)$, $[E:F_0]=[E':F_0]=n$, $[K:\mathbb Q]=4an^2$.

For the input use a $v$ by $\binom{v+k-2}{k-1}$ matrix with rows indexed by variables and columns by monomials of degree $k-1$. The entries indexed by $(j,\nu)$ represent $x_j x^\nu$. Equate positions with the same total multi-index, set unused coordinates to zero, and impose every defining equation multiplied by each monomial completing its degree to $k$. These are linear conditions and use a single zero-output map after row reduction. The [four minor maps and conjugation check](uniform-slack.tex#L253-L290) apply to this rectangular array since $l^2\le n$. Their product equation says that the array has rank at most one, and the coefficient comparison forces rational coefficients. Repeating columns according to all orderings of their monomials gives a symmetric tensor with first flattening of the same rank. Thus any nonzero input spans exactly the line of $x^{\otimes k}$ for a unique rational projective point, and the completed equations give exactly $Z$.

Take $\beta:V_{F_0}\to E'$ inducing injective multiplication maps $\beta_j$ through degree $L$, as in the [evaluation argument](uniform-slack.tex#L293-L306). On $x^{\otimes k}$ reserve the following outputs for the tests
$
        Z_{i,j}= Q(x)^{k/2-ij}\beta(Y_i)^{2j},
                       \qquad 0\le j\le4.
$$
They are homogeneous of degree $k$ and therefore given by linear maps on the input. Both lists share $Z_{i,0}=Q(x)^{k/2}$. There are at most **nine** distinct output positions. The even powers allow the nonvanishing scalar normalization even for the odd list.

There are at most fourteen maps counting the zero and four minor maps, hence at most thirteen recorded outputs including $X'$. In the [projective descent](uniform-slack.tex#L351-L419) each extra output uses one entry, one intermediate to test its invariance and five trace helpers. The width is at most $2+12+13+14\cdot5+4=101$. The anchors, commutation condition, and proof that the input is nonzero are unchanged. Each map has the same unique certificate after descent. The [invariant-plane construction](uniform-slack.tex#L420-L490) consequently uses even dimension $D\le14\cdot101^2+2=142816<150000$. It uses only the existence of the ordinary quadratic check and the four twisted lists, regardless of their numbers of rows.

All constants in the [rounding and five-request proof](uniform-slack.tex#L724-L831) still apply. In particular, with repetition length $r$, put $R=r[K:\mathbb Q]$, $N=24DR$ and $R_*=RM/n$. Then $R/2<R_*\le R$, $R_*\ge N/10^7$. The requests have rank $N/2$, and exact budgets are $N/2,N/4$. Exact projected preparations are in bijection with $Z(\mathbb Q)$ and have pairwise distance at least $2R_*$. With $\max(h_0,\lfloor\eta N\rfloor)$ added to both budgets, each successful projected preparation has subspace distance below $R_*/32$ from a unique, effectively recoverable exact one.

For the dimension estimate take a prime $p$ between $B$ and $2B$ by Bertrand's postulate, with $B=[K:\mathbb Q]+10^{20}(1+h_0)+10$, and use $r=p^2+p+1$. The [six unitary models](uniform-slack.tex#L513-L587) require enough distinct non-self-conjugate characters in conjugate pairs, ensured by $p>[K:\mathbb Q]+2$. The gap estimate there is uniform in $p$. This choice gives $\lfloor\eta N\rfloor\ge h_0$ and the claimed bound.

### Two consecutive exponents at a time

For the chosen nonzero row $\alpha$ let $V'=\ker\alpha$ and $\alpha(u)=1$. On output $j$ use the coefficient space
$$
 A_j=\bigoplus_{\substack{0\le b'\le L-2j\\b'\equiv0,1\pmod{10}}}
        u^{b'}\operatorname{Sym}^{L-2j-b'}V'
             \ \subseteq\operatorname{Sym}^{L-2j} V .
$$
All exponents $0,\ldots,L$ occur exactly once as $b'+2j$, so $\sum_j\dim A_j=M$. For $Y=Y_i$ one has
$$
 \dim\sum_{j=0}^4 Y^{2j}A_j=
 \begin{cases}
    \dim A_0 & \alpha(Y)=0,\\
    M & \alpha(Y)\ne0 .
 \end{cases}
$$
In the first case multiplication stays inside $A_0$, including all the boundary summands. In the second, taking highest $u$-powers gives a triangular map with nonzero diagonal multipliers $\alpha(Y)^{2j}$ and all required coefficient spaces.

Put $b_s=\dim\operatorname{Sym}^{L-s}V'$ for $0\le s\le L$, zero for larger $s$. This is a decreasing list of sum $M$. For each positive multiple of ten, $b_{10a}+b_{10a+1}$ is at most one fifth of the sum of the ten entries ending at $10a$. Thus
$$
 \frac{\dim A_0}{M}\le\frac15+\frac{2b_0}{M}
 =\frac15+\frac{2(m-1)}{L+m-1}<\frac15+\frac1{64}<\frac14-\frac1{32}.
$$

Use the [trace-pairing probe](uniform-slack.tex#L873-L903) with $\beta_{L-2j}(F_0\otimes A_j)$ in position $j$ of the chosen list. More explicitly, for an $E'$-basis $u_1,\ldots,u_s$ of $K$, allow all trace rows on these five positions with coefficients in $\bigoplus_h u_h\beta_{L-2j}(F_0\otimes A_j)$, independently on each repetition coordinate. Their rank is $2rsM=R_*$. On the exact annihilator these five entries range over common $K$-multiples of the five outputs, since they occur in a target line. The rational factors $Q(x)^{k/2-ij}$ are nonzero. Therefore the deficit equals $2rs\dim\sum_j Y^{2j}A_j$. The zero test uses rows on the absent padding block. For a nonzero constant take $R_*$ independent trace rows on the common zeroth position, which has full image on the annihilator. Changing the projected preparation within $R_*/32$ changes each deficit by less than this amount, proving both thresholds at once.

## What a single symmetric degree can read

Here is a limitation even if a test is free to mix all the allowed coefficients rather than taking separate summands. Let $V$ have dimension $m\ge2$, let $U$ be any nonzero multiplicity space and write $M=\dim\operatorname{Sym}^L V$. Consider the linear map
$$
 B_x:\bigoplus_{j=0}^s U\otimes\operatorname{Sym}^{L-a_j}V
 \longrightarrow U\otimes\operatorname{Sym}^L V,\qquad
 (v_j)\longmapsto v_0+\sum_{j=1}^s F_{x,j} v_j,
$$
where $a_0=0$, $1\le a_j\le L$ and the multipliers $F_{x,j}\in\operatorname{Sym}^{a_j}V$ can be arbitrary functions of the input. A common invertible change of output coordinates depending on $x$ is harmless. Tests use the rank of $B_x$ restricted to any fixed subspace of its domain. This includes the coefficient tests above after the trace pairing, with $U$ accounting for field basis and repetition. It allows many nonhomogeneous choices of the dependence on $x$.

If one test has a rank difference of at least $\gamma M\dim U$ on two inputs, then
$$
         s\frac{L}{L+m-1}\ \ge\ \gamma .
$$
Indeed the difference of the two maps vanishes on the zeroth summand. The others have total dimension at most $s(\dim U)\binom{L+m-2}{m-1}$. Restriction cannot increase that bound on the rank of the difference, which bounds the difference of ranks. Consequently for fixed $s$ and $\gamma>0$, $L\ge(\gamma/s)(m-1)$ and
$$
 M=\prod_{j=1}^{m-1}(1+L/j)\ge (1+\gamma/s)^{m-1}.
$$
The same conclusion holds if the zeroth map is a fixed map up to a nonzero scalar, by rescaling before comparison. No positivity or disjointness of coefficient sets is needed.

In particular, an encoding of the $v$ coordinates by a linear injection into $V$ with this type of probe, a bounded number of positions and a fixed relative rank gap requires exponential dimension in $v$. The construction meets this order for all linear tests. The general question of polynomial rank remains open. One would have to avoid the dimension loss from the smaller symmetric degrees, for example by changing the coefficient algebra. Pairwise separation of preparations by itself gives no such family of tests.
