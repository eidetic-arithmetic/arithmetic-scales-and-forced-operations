# Nine-row generating functions and integral splitting — selected proof input

The following four sections are reproduced verbatim from the mathematical source `full-series.md` at Math `744fcdd4601f`, source blob `ce34ec0dae913128fdc744ec187d9e8cffffb893`, for the 27-row audit. The original proof input is part of the Eidetic Arithmetic research programme. No other internal map material is included. Historical private links are retained as source locators, not promises of public access.

## Counting new observations

In the [full divisor model](studies/01-foundations/theorems.md#recovering-the-group-presented-by-an-addition-table) an addition of nonnegative integers is admitted at period $L$ when the residues add without carry at every divisor of $L$. An observable has value zero at zero and respects every admitted addition. Divide the $A$-valued observables by the elementary span of $x\mapsto\lfloor x/d\rfloor$ for $d\mid L$ to obtain the ghost group $G_L(A)$. At $pL$ one has maps $U_pR(x)=R(x)$ and $V_pR(x)=R(\lfloor x/p\rfloor)$ from period $L$ for each prime $p$. The birth group $B_L(A)$ is the quotient of $G_L(A)$ by the images of both maps from $L/p$ for all primes $p\mid L$. We use $L_a=9\cdot2^a$, $\mathcal G_a=G_{L_a}$, $\mathcal B_a=B_{L_a}$ and $U,V$ for the operations at two.

**Theorem.** For every abelian group $A$ there are natural isomorphisms (after fixed choices of representatives)
$$
\mathcal G_a(A)\simeq A^{g_a},\qquad \mathcal B_a(A)\simeq A^{b_a},
$$
where
$$
B(t)=\sum_{a\ge0}b_at^a
=\frac{t^2(1+t^2)(1+t+2t^2+t^3)}
{(1+t)(1-t-t^3)},\qquad
G(t)=\sum_{a\ge0}g_at^a=\frac{B(t)}{(1-t)^2}.
$$
One can take integer representatives for the birth coordinates whose monomials under $U,V$ give the asserted coordinates of $\mathcal G_a(A)$ for every $A$. In particular the contributions of a birth with arbitrary coefficients in $A$ form a shifted copy of $A\otimes_{\mathbb Z}\mathbb Z[U,V]$ in the direct sum over the row. Multiplication by integers on $A$ is all we need.

For comparison, the counts through the first dozen nontrivial degrees start as follows. The two lines answer different questions even when no torsion is present.

$$
\begin{array}{c|rrrrrrrrrrrr}
 a&2&3&4&5&6&7&8&9&10&11&12&13\\\hline
 b_a&1&1&4&4&8&10&16&22&34&48&72&104\\
 g_a&1&3&9&19&37&65&109&175&275&423&643&967
\end{array}
$$

Put $P(t)=t^2(1+t^2)(1+t+2t^2+t^3)$ and let $\rho$ be the positive root of $1-t-t^3$. Then
$$
b_a\sim c\rho^{-a},\qquad g_a\sim\frac{c}{(1-\rho)^2}\rho^{-a},\qquad
c=\frac{P(\rho)}{(1+\rho)\rho(1+3\rho^2)}.
$$
Indeed the positive pole is simple and strictly dominant by equality in the triangle inequality.

## The difference between the halves

At period $M$ call $(x,y,z)$ a top triple if its sum is $M-1$ and the residues at every divisor $d$ sum to $d-1$. Completing any admitted pair of residues by the complement of its sum gives such a triple. Thus on residues an observable with value zero at zero is exactly a function whose sum on every top triple equals its value at $M-1$. To see the converse, first use triples with a zero entry for complementarity. The value at $M$ can be assigned freely, giving $R(qM+x)=qR(M)+R(x)$ for $0\le x<M$.

Now set $M=L_a$, $n=2^a$. For each top triple at $M$, consider the three ways of adding $M$ to one entry. Call a position eligible if the resulting triple is a top triple at $2M$. These are all the top triples at $2M$, since reduction at $M$ must give a top triple and exactly one entry must exceed or equal $M$.

Use headers $h=\lfloor x/n\rfloor$ from 0 through 8. The three headers sum to 8 and their residues modulo three sum to 2. The test at each new modulus $2nb$ for $b=1,3,9$ asks for exactly one high bit among the three entries. Before the lift the bits $\lfloor h/b\rfloor\bmod2$ sum to zero or two because the residues at $nb$ already sum to $nb-1$ and $(M/(nb))-1$ is even. Adding $M$ toggles a bit. When there are two ones one must choose a position with a one. This gives the complete table, with headers in increasing order and positions numbered from the left.
$$
\begin{array}{c|c}
\text{headers}&\text{eligible positions}\\\hline
008&123\\
017&23\\
026&123\\
035&23\\
044&23\\
116&12\\
134&2\\
233&23
\end{array}
$$
In particular every triple lifts. On the residues modulo $M$ join the entries at any two eligible positions of one triple. Denote the set of connected components by $\mathcal C_a$, its size by $C_a$ and the component of zero by $O$. The headers $0,2,6,8$ belong precisely to $O$, by the triples $(0,x,M-1-x)$ and the table. All other components stay within one of the three header sets $\{1,7\},\{3,5\},\{4\}$.

For an observable at $2M$ write
$$
H_R(x)=R(x+M)-R(x)-R(M)\qquad(0\le x<M).
$$
Comparing two eligible placements shows that $H_R$ is constant on the components and vanishes on $O$.

**Every such function occurs for $a\ge1$.** For $0\le x<M$ set
$$
q(x)=\lfloor x/2^{a-1}\rfloor,\qquad
\epsilon(x)=\mathbf 1_{q(x)\in\{3,6,7,8,15\}}.
$$
Given component values $H$ vanishing on $O$, define on the two halves
$$
R(x)=-\epsilon(x)H(x),\qquad R(x+M)=(1-\epsilon(x))H(x)
$$
and extend periodically. This has $R(0)=R(M)=R(2M-1)=0$. For triples of types 008 and 026 all terms vanish. In each other triple exactly one entry has $\epsilon=1$ and it occupies an eligible position. Here is the entire check, dropping the last $a-1$ bits by successive division by two, which takes top triples to top triples.
$$
\begin{array}{c|l}
017 &(0,2,15),(0,3,14)\\
035 &(0,6,11),(1,6,10),(0,7,10)\\
044 &(0,8,9)\\
116 &(2,3,12)\\
134 &(2,6,9)\\
233 &\varnothing
\end{array}
$$
These lists at period 18 follow by appending one bit to each header with exactly one bit equal to one, testing at 3 and 9. Positions tied at the same header may be interchanged. The chosen entry and the lifted one are in the same component, so the lifted sum is zero. This proves additivity and gives an integral section. In particular the indicator of any single component other than $O$ gives a representative supported on one lift of each of its vertices, with coefficients $\pm1$.

If $H_R=0$, the lower half is an observable at $M$ with the indicated value $R(M)$. Indeed each triple lifts and the increment is constant. Its $U$-extension agrees with $R$ up to a multiple of $\lfloor x/(2M)\rfloor$. For elementary functions the divisors of $M$ give zero difference $H$. The remaining three floors at $2n,6n,18n$ give respectively
$$
p(h)=h\bmod2,\qquad s(h)=\lfloor h/3\rfloor\bmod2,\qquad 0.
$$
The first two can be read off separately on headers 1 and 4. Hence $U$ is injective on ghost groups (an elementary extension must have both new coefficients zero, and the last floor has zero restriction through $M$). For $a\ge1$ there is a split identification
$$
Q_{a+1}(A):=\mathcal G_{a+1}(A)/U \mathcal G_a(A)\simeq
\{H\colon\mathcal C_a\to A:H(O)=0\}/(pA+sA)\simeq A^{C_a-3}.
$$
Use the components of $n$ and $4n$ to fix the two coordinates to zero before applying the section.

## Birth coordinates

We use the boundary vanishings $\mathcal G_0=\mathcal G_1=0$ and $G_{3\cdot 2^j}=0$ for all $j$, valid over every abelian group. These are the prime power case and the [two boundary strips of *Infinitely Many Primitive Births on Two Primes*, §4](https://github.com/Jason1649/Math/blob/7a4ff96b9e8f3f4133b919730eea15cc6228f014/research/relational-possibility/14-Ghost-Observables-and-Missing-Identities/04-Fertility-at-Fixed-Prime-Support/paper.tex#L98-L130). Thus only the parents at two contribute.

For $a\ge2$, dropping the last bit induces a surjection $\pi:\mathcal C_a\to\mathcal C_{a-1}$. Indeed the projected triple is still a top triple, with unchanged headers and eligible positions, and every vertex has a preimage. The map $V:Q_a\to Q_{a+1}$ is pullback along $\pi$ by the very definition of $H$. Therefore it is split injective, since $p,s$ are also pulled back and the zero component is preserved. In fact
$$
\mathcal B_{a+1}(A)\simeq A^{\mathcal C_a}/\pi^*A^{\mathcal C_{a-1}}
\simeq A^{C_a-C_{a-1}}.
$$
Here dropping the zero-coordinate constraint does not change the quotient, since the fiber of $O$ consists only of $O$. Choose one component in every fiber. Subtracting its value from all others gives the indicated birth coordinates, and the indicator functions of all unchosen components give integer sections by the two-half construction. The exceptional initial degree 2 uses $Q_2$ itself.

In each degree the splitting of $Q$ into $V$ of the preceding degree and its chosen birth coordinates makes the $V$-descendants of births a basis modulo $U$. Since $U$ is injective, lifting that basis and adjoining the $U$-descendants of the preceding basis gives the full monomial decomposition by induction. This proves the identity $G(t)=B(t)/(1-t)^2$ over arbitrary coefficients, with no appeal to dimension comparison. At period 288 the four measurements from [isolated pairs](studies/01-foundations/theorems.md#counting-the-coincidences) account for only two of the four new directions. At period 72 there is one birth and no isolated pair at all.

## Counting the components

For $0\le h\le8$ let $K_h(a)$ count components of the undirected comparison graph on the header interval $[hn,(h+1)n)$. Join $x,z$ if $x\bmod d\le z\bmod d$ for every $d\mid M$, or the reverse. Complementation $x\mapsto M-1-x$ reverses all inequalities, so $K_h=K_{8-h}$, and $K_0=K_8=1$.

For the components on $\{1,7\}$, $\{3,5\}$ and $\{4\}$, the triples 017, 035 and 044 first identify each entry with its complement by taking the header-zero term equal to zero. The general triple of each such type joins $x$ to the complement of $z$ for precisely the comparisons $x\le z$ within the same header. Indeed $z-x<n$ and $(z-x,x,M-1-z)$ is a top triple precisely under those residue inequalities. For header 4 one must additionally identify complements within the interval. There is no triple 233 at $a\ge1$. The triple 116 only survives to length one, where it joins 2 and 3. Its first prefix $(2,3,12)$ cannot be extended since the doubled first two residues at nine are 4 and 6 and appending a bit cannot reduce either.

Here we use the [word rule for comparisons](https://github.com/Jason1649/Math/blob/7a4ff96b9e8f3f4133b919730eea15cc6228f014/research/relational-possibility/14-Ghost-Observables-and-Missing-Identities/04-Fertility-at-Fixed-Prime-Support/paper.tex#L105-L110). The $a$ binary digits below the header are ordered bit by bit by the pure power tests. At every cut the two prefixes must be ordered modulo 3 and 9. These conditions are sufficient since each remainder at $2^jb$ has the form $2^j(\text{prefix}\bmod b)+\text{suffix}$ with ordered suffixes. Consequently within the first-bit halves the graphs are those for headers $2h$ and $2h+1$ reduced modulo nine at length $a-1$. A crossing comparison needs ordered first digits $0,1$.

For header 4 there is no crossing (8 to 0), and the two connected halves are exchanged by complementation. This contributes one component. Thus $C_1=4$ and for $a\ge2$
$$
 C_a=2+f_a+e_a,\qquad f_a=K_1(a),\quad d_a=K_2(a),\quad e_a=K_3(a).
$$
The three sequences have initial values and recursions
$$
\begin{array}{c|rrrr}
a&0&1&2&3\\\hline
f_a&1&2&2&3\\
d_a&1&1&2&2\\
e_a&1&1&1&4
\end{array}
\quad
\begin{aligned}
 f_a&=d_{a-1}+e_{a-1} &&(a\ge1),\\
 e_a&=d_{a-1}+f_{a-1} &&(a\ge3),\\
 d_a&=2+f_{a-2} &&(a\ge4).
\end{aligned}
$$

For header 1 there is no crossing since 2 to 3 fails modulo three. For header 3 a crossing starts with 6 to 7, then reduces to 3 to 5 or 3 to 6 (4 to 6 fails modulo three). At a third bit the left prefix has residue 6 or 7 at nine, the right at most 4. This proves the first two recursions with the complement symmetry.

For header 2 the four quarters in order have prefix residues $8,0,1,2$ at nine. A comparison across the middle can only go from the second quarter to the fourth. The first quarter fails the residue comparison at nine and going from the second to the third would decrease the second binary digit. The first quarter is isolated from the second by the 8 to 0 test. Every point in the fourth quarter is above the least point of the second, which has all remaining bits zero and prefix residue zero. Hence the second quarter, itself connected, absorbs the entire fourth. When $a\ge4$ there is no comparison from the third to the fourth, by the preceding no-crossing proof for header 5, the complement of 3, at length $a-1$. This leaves the connected first quarter, the merged pair, and precisely the graph of header 1 at length $a-2$ in the third quarter. For $a=2,3$ the entire right half is connected since $K_5(1)=K_5(2)=1$, so $d_a=2$. The length-one and length-two values for $e$ follow from the comparisons of 6 to 7 and of 12 to each of 13, 14, 15. The comparison of 4 to 5 gives $d_1=1$.

It follows that $b_2=C_1-3=1$, $b_3=C_2-C_1=1$, and
$$
 b_{a+1}=C_a-C_{a-1}=2d_{a-1}\quad(a\ge3).
$$
Since $f_a-e_a=(-1)^a$ for $a\ge2$, we get $d_a=d_{a-1}+d_{a-3}+(-1)^a$ for $a\ge5$, with $d_4=4$. Thus
$$
 D(t)=\sum_{a\ge0}d_at^a=\frac{1+t+t^2}{(1+t)(1-t-t^3)},\qquad
 B(t)=t^2+t^3+2t^2(D(t)-1-t),
$$
which simplifies to the claimed formula.

