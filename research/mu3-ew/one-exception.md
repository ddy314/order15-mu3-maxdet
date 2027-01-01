# The exact mixed-colour optimum at order 51

**Theorem.** Let $H$ have order 51 over $\mu_3$. If either the row
or the column colours are mixed, then
$$
 Q(H)\ge375,\qquad |\det H|^2\le48^{25}54^{24}\cdot2604.
$$
If either bound is attained then $Q=375$ and, on at least one side,
the 50 ordinary vertices form a unit matching, with every exceptional
link of squared modulus three. The [weighing matrix](../../outputs/bw25_16.json)
in the repository attains both bounds by the [paper's construction](../../paper/paper.tex).

Assume throughout that $Q\le375$ **or**
$|\det H|^2\ge48^{25}54^{24}\cdot2604$. By the
[projection theorem](two-exceptions.md) each side has just one
exceptional index. We use the side with more active ordinary
vertices as the row side, by adjunction if needed. The key is that
the determinant would require many triangles of a prescribed total
weight, while repeated short relations concentrate their neighbours
on very few vertices.

## 1. What the determinant would require

Write the ordinary row Gram block as $D=51I+3T$ and the exceptional
link column as $g$. Put

$$
 e=\tfrac12\|T\|_F^2,\qquad C_3=\operatorname{tr}(T^3),\qquad
 \Delta=\sum_i (|g_i|/\sqrt3-1).
$$

The colour rules give $T$ Eisenstein integral and each $|g_i|^2$
in $3+9\mathbb Z_{\ge0}$. Put $Q=9e+\|g\|^2$ as usual.
When $Q\le375$, simply use $e\le25$. For the rest of this section
assume $Q>375$, so the determinant benchmark must hold. In this
case $e=25$ requires $\Delta\ge1$.

Clip $g$ to the vector $w$ with the same phases and entries of
modulus $\sqrt3$. Cauchy–Schwarz gives

$$
 g^*D^{-1}g\ge\frac{|w^*g|^2}{w^*Dw}
 \ge \frac{3(50+\Delta)^2}{2550+6e}
$$

since $\sum |T_{ij}|\le2e$. The Schur complement and the tangent
line for the logarithm at $51-150/54$ now give

$$
 L=-\log\det(I+T/17)< F(e,\Delta)
 :=0.086656+\frac{150/54-3(50+\Delta)^2/(2550+6e)}{51-150/54}.
 \tag{1}
$$

Here $-25\log(288/289)<0.086656$ by the power series.

Two numerical consequences will be useful. First, padding the
nonzero eigenvalues of $T$ to length $r$ and using the determinant
envelope gives

$$
 \exp(-L)\le (1-y)^{r-1}(1+(r-1)y),\qquad
 y=\sqrt{2e/(r(r-1))}/17.
$$

This gives the following ceilings.

| upper bound $r$ on rank | 2 | 3 | 4 | 5 | 6 | 50 |
|---|---:|---:|---:|---:|---:|---:|
| upper bound on $e$ | 25 | 27 | 28 | 29 | 30 | 32 |

For reproducibility, at the first forbidden $e$ in each column
round $y$ down to six decimals. The resulting envelope lies below
$1-F+F^2/2-F^3/6$ for $F=F(e,0)$. The difference between minus
the log envelope and $F(e,0)$ increases with $e$, since the former
has derivative $1/[289(1-y)(1+(r-1)y)]\ge4(r-1)/(289r^2)$ and
the latter has derivative below $0.00015$. Here $y<1$ follows
from positivity of the Gram and its fixed trace.

Second, the cubic Jensen bound (applied just to $D$) reads

$$
 L\ge\frac{e}{289(1+C_3/(51e))}.
$$

Indeed integrate $x-\log(1+x)=x^2\int_0^1 z/(1+zx)\,dz$ on the
eigenvalues of $T/17$ and use Jensen with weights proportional to
$x^2$ and density $2z$. Consequently

$$
 \begin{array}{ll}
 C_3>48+54(e-26), &26\le e\le32,\\
 C_3>32, &e=25,\\
 C_3>97, &24\le e\le26,\ \Delta\ge4 .
 \end{array} \tag{2}
$$

These follow by substituting $0,1,4$ respectively for $\Delta$
in $51e(e/(289F)-1)$. For the first row the difference from the
claimed linear bound, multiplied by $289F(2550+6e)$, is positive
at 26 and has positive coefficients as a cubic in $e-27$.

## 2. A triangle estimate that discounts repeated short rows

Use weighted degrees $d_i=\sum_j |T_{ij}|^2$ on the $u$ active
vertices. A *unit* is in $\pm\mu_3$. Define

$$
 W=\sum_{i\sim j} w_{ij}(\min(d_i,d_j)-w_{ij}),\qquad
 w_{ij}=|T_{ij}|^2,
$$

on ordered edges. Then $C_3\le cW$ where $c=3/(2\sqrt2)$.
In fact order the vertices by degree. A triangle $i<j<k$ of
weights $a=w_{ij},b=w_{ik},f=w_{jk}$ uses $2a(2b+f)$ of $W$
by expanding at the earlier endpoint, and contributes at most
$6\sqrt{abf}$ to $C_3$. The inequality follows by AM–GM.

At any integer baseline $d$ put $x_i=(d_i-d)_+$, $X=\sum_i x_i$. Then

$$ W\le 2e(d-1)+X(X-1). \tag{3} $$

Indeed above the baseline term, each positive surplus is at most
$w_{ij}(1+\min(x_i,x_j)-w_{ij})\le x_ix_j$ by integrality.
The ordered sum is at most $X^2-\sum_i x_i^2\le X(X-1)$.

We will also use this variant for $d=3,4$. Suppose all degrees
are at least $d-1$ and all $b$ rows of degree $d-1$ consist of
units on a common set of $d-1$ neighbours. Then

$$
 t=2e-d(u-1)\ge0,\qquad
 C_3\le c\big[2e(d-1)-2\min(b,d)(d-1)+t(t-1)\big].
 \tag{4}
$$

If $b\le d$, then $0\le X=t+b-d\le t$. The low vertices form an
independent set, and each ordered edge incident to them saves one in
(3). This proves (4) in this case.

Otherwise delete $p=b-d$ low vertices. Their common neighbours
still have degree at least $d$, so the new excess is
$X=t-(d-2)p\ge0$. All internal edges among the common neighbours
use at most $X/2$ total weight since each already sees $d$ low
vertices. Thus the deleted triangles add back at most
$6p\sqrt{\binom{d-1}{2}X/2}$ by Cauchy–Schwarz. This is covered
by the savings in (4), since

$$
 t(t-1)-X(X-1)\ge 2(d-2)pX,\qquad
 6\sqrt{\binom{d-1}{2}X/2}
 \le c\big[2(d-1)^2+2(d-2)X\big].
$$

The second inequality follows by AM–GM. This proves the variant.

## 3. Projection and the large supports

Return to both hypotheses. Recall that $u\ge v$, where $v$ counts
active vertices of the ordinary column graph. A triangle vertex has degree at
least two. On all triangle vertices together the degree sum is
therefore at most $2(2e-u)$, so

$$ C_3\le [2(2e-u)]^{3/2} \tag{5} $$

by restricting to these vertices and using the eigenvalues.

If $u\ge47$, $Q>375$ and $e\ge25$, (5) contradicts (2). For the
linear row in (2) check the two endpoints by convexity, using
$u=47$ in (5) for the weakest bound.
If $u=50$, the only remaining possibility is $e=25$ and $Q=375$,
giving the required matching. We finish with its determinant in §7.
Assume henceforth $u<50$, so both sides have ordinary isolates.

We now change one corner, allowing its value to leave the alphabet.
Scale the exceptional row and column to ones. Recompute $T,g$ in
these phases. Let $z$ be the common exceptional link at ordinary isolates, given by
$(HH^*)H=H(H^*H)$ on the isolate rectangle. Replacing the corner
by $1-\bar z$ gives $X_0$ with

$$
 X_0X_0^*=51I+3M,\qquad
 M=\begin{pmatrix}T&a\\a^*&\tau\end{pmatrix},
 \quad a=(g-z\mathbf1)/3 .
$$

Here $a$ is integral by the colour congruence, and
$\tau=(|z|^2-2\operatorname{Re}z)/3$. On the $s=50-v$ isolated
ordinary columns the same common link $z$ is cancelled in the
column Gram. Thus for the matrix $Y$ of those columns,
$X_0^*X_0$ has the indicated columns of $51I$, so $MY=0$ and
$Y^*Y=51I$. Thus the projection $P=I-YY^*/51$ contains the
image of $M$ and has diagonal $p=(v+1)/51$. The ordinary columns
of $M$ are called relations. For $\mu$ the mean of the ordinary
parts of $Y$,

$$
 a=-T\mu,\qquad \tau=\mu^*T\mu,\qquad \|\mu\|^2=p/(1-p).
$$

In particular

$$
 2\le\operatorname{rank}T=\operatorname{rank} M\le p(u+1),
 \qquad
 |a_i|^2\le \frac{p}{1-p}d_i,\qquad
 |T_{ij}|^2\le \frac{p}{1-p}d_i .
 \tag{6}
$$

Here $T\ne0$ by the [completion lemma](two-exceptions.md).
Averaging $MY=0$ gives the two identities for $a,\tau$, and the mean
of the full columns of $Y$ has squared norm $51/s$. In particular
$M=\binom{I}{-\mu^*}T\binom{I}{-\mu^*}^*$. The rank bound uses
projection trace on the active indices and the corner $h$.
The last two follow from the norm bound and from
$|w_i|^2\le p\|w\|^2$ for $w\in\operatorname{im}P$.
Every nonzero relation has at least $1/p$ nonzero coordinates.
More generally, any $j$ independent relations require at least
$j/p$ coordinates in their combined support.

Let $f$ count the distinct neighbours of ordinary leaves, where
leaves have just one neighbour regardless of weight. Their neighbours
are constant on $Y$ by the leaf relations and the all-ones row $h$.
Consequently

$$
 f\ge u-e,\qquad (f+1)(50-u)\le(f+1)s\le51 .
 \tag{7}
$$

Indeed each tree component contributes a neighbour, and the
$f+1$ constant rows of $Y$ have rank one.

When $47\le u\le49$, we have $e\le25$ by (5) and the preceding
comparison. At most $3(50-u)$ vertices are outside unit pairs, since
each connected component of size $m\ge3$ spends $2e_{\rm comp}-m\ge m/3$
by connectivity, and a nonunit pair satisfies this too. Thus $f\ge38$
and (7) gives $s=1$, forcing $u=v=49$. Now $e=25$ and $Q\le375$,
so all exceptional links are minimal on both sides. Both ordinary
graphs consist of an isolate, a path on three vertices and 23 unit
pairs. Indeed the total degree above one on the active set is one.

Write $G=HH^*,K=H^*H$. Each of $G-51I,K-51I$ has a
one-dimensional kernel supported on at most three coordinates.
Indeed the ordinary isolate forces the exceptional coordinate to
vanish. The ordinary kernel is spanned by the isolate and a vector
on the two path ends. The remaining equation is nonzero on the
isolate. Now $H$ carries the column kernel into the row kernel,
multiplying norms by $\sqrt{51}$. A matrix of unit entries restricted
to three rows and three columns has norm at most 3, a contradiction.

Also (7) excludes $35\le u\le46$ as $(u-31)(50-u)>51$.

**Suppose $25\le u\le34$.** Here $f\le2$, with $f\le1$ for
$u\le32$. Delete all leaves. This preserves every triangle and
leaves excess $X$ above baseline two at most
$2e-2u+2f\le2e-48$. Indeed with $b$ leaves and $j$ isolated pairs
of leaves, at least $b-j$ edges are deleted and at least
$u-b-f+2j$ remaining vertices still have degree at least two.
In particular $e\ge24$.
By (3),

$$
 C_3\le c[2e+(2e-48)(2e-49)] .
$$

For $27\le e\le32$ this contradicts (2) by checking both endpoints.
If $e\le26$ and a leaf exists, (7) gives $u\le27$. Its neighbour
is constant on at least 23 positions, forcing $|g_i|\ge9$ by
taking real parts after rephasing. This forces
 $Q\ge9e+49\cdot3+81>375$ and $\Delta\ge4$,
again contradicting (2).

Without leaves, $e=25,26$ and $25\le u\le e$. There is no detached
triangle of unit edges. Its determinant is twice the real part of
a unit, so its three columns would be independent relations on four
coordinates, whereas $4p\le4\cdot27/51<3$. All edges are units
since a nonunit would raise both endpoint degrees by at least two
above the minimum two, with total excess at most two. Every triangle
therefore meets a vertex of degree above two. There are at most
$\binom42=6$ triangles, using the two available excess degrees.
At $e=25$ there are none. This contradicts (2) if $Q>375$.

Thus the only remaining possibility here has $e=u=25$ and $Q=375$,
so the graph consists of cycles of total size 25 and the exceptional
links all have squared modulus three. No two rows of $Y$ are proportional,
since agreement after rephasing on at least 25 places would force
inner product modulus at least 12. For each
active vertex the two neighbouring rows of $Y$ therefore have a
nonzero constant linear combination with unit coefficients, by $MY=0$.
Two complex numbers of modulus one with fixed nonzero sum are fixed
as an unordered pair. Hence each neighbour row takes two values, and
the two induce the same partition of the isolated columns into level sets. For one
partition there are only two such ternary rows up to phase.
Moving by two steps around an odd cycle visits the entire cycle,
forcing at least three rows for the same partition. Since the active
order 25 is odd, this is impossible.

## 4. Short relations on the smaller supports

Now $10\le u\le24$ by (6). We give details on the two short
relation facts needed here, following the isolated-column frame
argument of [the small-support note, §1](small-support.md).

**For $v\le17$ no nonzero relation has support at most three.**
Two coordinates cannot suffice by projection. For a relation on
three, any two of the corresponding rows are independent by the
same projection test. Choose a column and dephase its three entries
to ones. Another column must be nonconstant there and cannot take
just two values, since the coefficients sum to zero and are nonzero.
Solving with this column gives coefficients proportional to the
three roots. After phases the relation has all coefficients one.
Every column on the triple is then proportional to
$(1,\omega,\omega^2)$ or its conjugate. Each type occurs at most
16 times. Indeed 17 occurrences exhaust the frame bound 51 on
its normalized direction, forcing every outside row orthogonal
to that ternary pattern on 17 positions, impossible. Hence $s\le32$,
a contradiction.

**Four-unit relations through the corner.** Suppose $v\le17$.
Every row of weighted degree three gives a four-unit
relation on its neighbours and $h$. Indeed the support bound forces
three neighbours, and $a_i$ is a nonzero Eisenstein integer of squared
modulus at most $3p/(1-p)<2$.

Choose one such relation per distinct support and normalize its
$h$ coordinate to one. Two distinct supports have at most two
coordinates in common since $5p<2$. Thus the sum of $j$ chosen
relations has squared norm at most $4j+2j(j-1)$ and squared
coordinate $j^2$ at $h$. This requires $p\ge j/(2j+2)$.
So $j\le2$, and $j\le1$ for $v\le15$. If two supports occur they
share an ordinary vertex. Otherwise the squared norm of the sum
is at most ten, giving $p\ge4/10$.

Thus all $b$ vertices of degree three meet one common neighbour,
which has degree at least $b$. Counting the excess above four
gives $2e\ge4u-b+(b-4)_+\ge4(u-1)$, also when $b=0$.

## 5. The range $v\le17$

When $u\le13$ the rank is at most three by (6), so the support is
complete multipartite. Indeed a zero-diagonal Hermitian matrix of
rank two or three is, up to sign, the Gram of nonzero isotropic
vectors for a form of signature $(1,k)$. Normalize the positive
coordinate to one. Orthogonality means proportionality by equality
in Cauchy–Schwarz.

For $u=12,13$ the minimum support degree is at least three, so
there are at least $3(u-3)$ edges by filling the largest possible
parts first. With $e\le27$ by rank, only $K_{3,9}$ with unit edges
remains. It has $C_3=0$, contrary to (2).
For $u=10,11$ the rank is two, $e\le25$ and the minimum support
degree is at least four. Only $K_{4,6}$ and $K_{5,5}$ remain, with
unit edges. Factor $T=fg^*+gf^*$ with $f,g$
unit on the two parts and zero elsewhere, using rank one of the
rectangular block. Then $a=\alpha f+\beta g$ with Eisenstein
coefficients and

$$
 |\alpha|^2/\|g\|^2+|\beta|^2/\|f\|^2\le\|\mu\|^2\le11/40 .
$$

At most one coefficient is nonzero and that one is a unit. Hence
$\tau=\mu^*T\mu=0$. The two nonzero eigenvalues of $M$ are
$\pm\sqrt m$ with $m=e+\|a\|^2$ between 24 and 31.
But $|\det X_0|^2=3^{51}17^{49}(289-m)$ has odd valuation at
17, impossible for an Eisenstein norm.

Let $u\ge14$. By §4, $2e\ge4(u-1)$.
This excludes $u\ge18$ outright, and $u=16,17$ by the rank
ceilings for $r=5,6$ respectively. For $u=15$, rank at most five
gives $e=28,29$ and (4) applies with $d=4$ since $v\le15$.
At 28 one has $t=0$ and at least four rows of
degree three, giving $C_3\le144c<156$ by (4). At 29 one has
$t=2$, giving $C_3\le176c<210$. Both contradict (2).

For $u=14$, rank at most four gives $e\le28$. A four-unit relation
would have $s\ge36$. Reduction modulo $1-\omega$ splits the four
unit signs two and two, giving $x+y=z+w$ among the rows of $Y$
after phases. At each position the unordered pairs coincide.
Each nonconstant matching occurs at most 16 times. Indeed if
$x=z\ne y=w$ occurs $k$ times, $(x-y+z-w)/2$ has squared norm
$3k\le51$ and its coefficient vector is unit. Equality at 51
would force orthogonality to $(x+y+z+w)/2$, whose inner product
with it would be a sum of 17 terms $\pm i\sqrt3$, impossible.
The other matching is identical. Thus each of the four cross
pairs would agree at least $s-16\ge20$ times after phases.
The full agreement count for ordinary rows rephased by
$\eta_i,\eta_j\in\mu_3$ is
$17+2\operatorname{Re}(\eta_i\overline{\eta_j}T_{ij})$.
At least two such pairs are ordinary, giving at least three
ordinary endpoints of nonunit edges. By (6) each has degree at
least eight since $p\le15/51$. The total degree would be at least
$3\cdot8+11\cdot3=57>56$. Thus every weighted degree is at least
four, forcing $e=28$ and all degrees four. Every edge is a unit
by (6). No vertex has a clique of neighbours, since this would
give a detached $K_5$ with at least two independent columns on
six coordinates including $h$, and $6p<2$. Hence
$C_3\le14\cdot 2(\binom42-1)=140$, contradicting (2).

## 6. The remaining range $18\le v\le u\le24$

Here $p<1/2$, so every support degree is at least two. Each row
of weighted degree two gives a three-unit relation containing $h$
since the corner coordinate is nonzero and $2p/(1-p)<2$ in (6).
These rows have common neighbours. Two distinct such supports
would either give rank two on four coordinates or, meeting only at
$h$, give projection diagonal $1/2$ there. Use (4) with $d=3$.
Then $t=2e-3(u-1)\ge0$, so $e\ge26$. For $28\le e\le32$,

$$ C_3\le c[4e+(2e-51)(2e-52)] $$

contradicts (2), again by convexity and the endpoints.

Thus $e=26,27$ and $u\le19$. If there is no degree-two row,
then $u=18$, $e=27$ and all degrees are three. Every edge is a
unit. A vertex with a clique of neighbours would give a detached
$K_4$, with rank at least three by a unit triangle, on five
coordinates including $h$. This contradicts $5p<3$. Thus
$C_3\le18\cdot4=72$, impossible.

Finally let $b\ge1$ be the number of degree-two rows. Put
$R=\sum_i(d_i-3)_+=2e-3u+b$. Their common two neighbours give
$R\ge2(b-3)_+$, so $b\le6$ and $R\le6$. At $e=26$ one has
$b\le4$ and $R\le2$, and at $u=19$ one has $R=0$.
All edges are units. Indeed a nonunit at $u=18$ would require
both endpoint degrees at least six by (6), forcing $R=b=6$.
But then the two common neighbours exhaust the excess and each
is incident only to the six low vertices. In fact for $b=6$ this
part is a detached $K_{2,6}$.

Every degree-three row now gives a triple on ordinary indices or
a four-unit relation through $h$, since $3p/(1-p)<2$. The second possibility cannot
coexist with the triple at $h$. Two shared coordinates would give
rank two on at most five coordinates, and sharing just $h$ would
give projection diagonal $5/11>p$. Distinct triple supports are
disjoint since $5p<2$. A triangle cannot contain two vertices of
degree at most three. Their two triples would intersect at the
third vertex and differ at the first.

For $b=6$ there are therefore no triangles. Otherwise $R\le5$,
and counting at the two or more high vertices of each triangle gives

$$
 C_3\le\frac32\sum_{d_i>3}d_i(d_i-1)\le18R .
$$

Here $4\le d_i\le8$ implies $d_i(d_i-1)\le12(d_i-3)$.
This is at most 36 for $e=26$ and 90 for $e=27$, contrary to (2).

## 7. Computing the optimum

The only remaining possibility is $u=50$ with $Q=375$.
Every ordinary vertex must have degree one with unit edge.
The ordinary Gram block $D=51I+3T$ has eigenvalues 48 and 54, each
with multiplicity 25. The exceptional link vector $g$ has squared
norm 150, so taking the Schur complement gives

$$
|\det H|^2
=48^{25}54^{25}(51-g^*D^{-1}g)
\le48^{25}54^{25}(51-150/54)
=48^{25}54^{24}\cdot2604 .
$$

This proves the theorem. The [companion rigidity argument](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/research/gram-stability/research/gram-stability/rigidity.md)
also forces the opposite matching and the phases. That stronger
statement is independent of the bound above.
