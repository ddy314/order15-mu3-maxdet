# Determinant loss along paths of single-entry changes

Let $d$ be entrywise Hamming distance on matrices of order $n$
over $\mu_3=\{1,\omega,\omega^2\}$, where $\omega=\exp(2\pi i/3)$.
Use the two normalizations
$$
 r(X)=|\det X|/n^{n/2},\qquad
 q(X)=\|XX^*-nI\|_F^2/(2n^2)=Q(X)/n^2.
$$
A path changes one entry at a time. Its intermediate matrices
can be arbitrary ternary matrices. Write $f(p)=3p(1-p)$.

**Theorem 1 (distance profile).** If $X$ is ternary Hadamard,
$t=d(X,Y)$ and $p=t/n$, then
$$
 q(Y)\ge f(p),\qquad
 r(Y)^2\le\left(1-\frac{3(n-t)}{n^2}\right)^t
          \le \exp(-f(p)).                                      \tag{1}
$$
At $t=0$ take the empty product as one. For $0<t<n$ equality in the first determinant bound holds
precisely for one edit or for a switch inside a Hadamard submatrix
of order three that changes a transversal and leaves that
submatrix Hadamard.

Over all orders, at each fixed rational $0<p<1$ the minimum
energy $q(Y)$ is $f(p)$ and the supremum of $r(Y)$ is
$\exp(-f(p)/2)$. The latter is never attained. They can be
approached **simultaneously**. Equivalently, allowing all
nonnegative rational $p$ and taking all orders together,
$$
 \inf_{X,Y:\ d(X,Y)=pn}q(Y)=\max(f(p),0),\qquad
 \sup_{X,Y:\ d(X,Y)=pn}r(Y)=\exp(-\max(f(p),0)/2),
$$
where $X$ is always Hadamard. For $p\ge1$ attainment of either
extremum is equivalent to membership in the
[exact distance spectrum](spectrum.md).
The asymptotic forms of both inequalities in (1) still hold
when the starting matrices only satisfy $r(X)\to1$.

**Theorem 2 (optimal paths).** Every path joining distinct ternary
Hadamard matrices of order $n\to\infty$ has
$$
 \max_{\rm path} q\ge 3/4-o(1),\qquad
 \min_{\rm path} r\le e^{-3/8}+o(1).                              \tag{2}
$$
Both constants are sharp, even for inequivalent endpoints.
More strongly, take **any** sequence of Hadamard pairs with
$$
 n<d(X,Z)=n+o(n).
$$
There are shortest paths between them such that, uniformly in
the number $t$ of edits already made, with $p=t/n$,
$$
 q(Y_t)=f(p)+o(1),\qquad r(Y_t)=\exp(-f(p)/2)+o(1).              \tag{3}
$$
Here the final value of $p$ is slightly greater than one.
The proof explains the strict lower inequality for the endpoint
distance. It forces the number of disjoint rectangles to grow.
This spreads the Gram error among many singular directions.

The extremal formulas also hold when distance is minimized over
row and column permutations and third-root scalings. Endpoints
in this version of (2) must be inequivalent. We give the argument
in Section 6.

## 1. A determinant on the set of edits

The energy assertion in (1) is the [rectangle inequality](separation.md),
equations (3) and (4), with zero initial Gram error. It is attained
for every integer $0\le t\le n$ by multiplying $t$ entries in one
row by $\omega$. Indeed the energy is the squared projection cost
$n^2-|n-t+t\omega|^2=3t(n-t)$, using the other orthogonal rows.

Put $D=Y-X$. Index the edits by $e=(i_e,j_e)$ and write
$d_e=D_{i_e j_e}$ and $\rho_e=Y_{i_e j_e}/X_{i_e j_e}$.
Introduce the $t$-square matrix
$$
 K_{ef}=\frac1n\,\overline{X_{i_f j_e}}\,d_f .
$$
Writing $D$ as the sum of the $t$ single-entry matrices gives
$$
 \det(I_n+DX^*/n)=\det(I_t+K)
$$
by $\det(I+AB)=\det(I+BA)$. This identity holds for arbitrary $X$.
If $X$ is Hadamard the left-hand side is $\det(Y)/\det(X)$.
Every entry of $K$ has modulus $\sqrt3/n$ and
$K_{ee}=(\rho_e-1)/n$ has real part $-3/(2n)$. Thus **all**
squared row norms of $I_t+K$ equal $c=1-3(n-t)/n^2$.
Hadamard's inequality in dimension $t$ proves (1), using
$\log c\le c-1$ for positive $t$. The empty case is immediate.

## 2. All equality cases for energy

There is an exact description of equality $q(Y)=f(p)$ for
$0<t\le n$. Form the bipartite graph of the edits with row and
column indices as vertices, ignoring isolated vertices.

* All multipliers are the same $\rho$.
* In each component $I_s\cup J_s$ the row neighbourhoods are
  totally ordered by inclusion. In particular these supports
  can be written as Ferrers diagrams.
* By row and column scalings make $X$ one on each **entire**
  rectangle $I_s\times J_s$, including the unedited positions
  in it. This must be possible. In this normalization every
  cross block $I_s\times J_r$ is constant for $s\ne r$ and
  the constants in the two directions have product $\rho$.

These conditions are also sufficient. Indeed the [rectangle
inequality](separation.md), Section 2, is strict after summation
if any pair of edits has opposite multipliers. To see this, take
such a pair. If a cross corner is unchanged
the corresponding unit is in $\mu_3$ with real part at least
$-1/2$. When both change with opposite multipliers the same bound
applies, and the only possible loss is paired with another term
with strict surplus. For a common multiplier $\rho$ put
$$
 z=\frac{X_{il}X_{kj}}{X_{ij}X_{kl}}
$$
at two edits $(i,j),(k,l)$. If zero, one or two of the cross
corners change, the three respective contributions to the
rectangle sum divided by three are
$$
 \operatorname{Re}(-\bar\rho z),\qquad
 \operatorname{Re}(-z),\qquad
 \operatorname{Re}(-\bar\rho z(\rho-2)/2).
$$
Each has minimum $-1$. Equality requires $z=\rho$ when neither
cross corner changes, and $z=1$ otherwise.

Two rows sharing an edited column therefore have constant phase
ratio throughout the union of their neighbourhoods. If each had
a private neighbour relative to the other, the two private edits
would have $z=1$ with both cross corners unchanged. Thus the
neighbourhoods are nested whenever they intersect.
Moreover any two rows in the same component intersect in this
sense. Otherwise a shortest chain of intersections gives three
rows with the outer two disjoint and both contained in the
middle row in terms of neighbourhoods. Their phase ratios to
the middle row force $z=1$ on a pair of outer edits, again
impossible.

The largest row neighbourhood now covers the component, giving
the claimed scalings. Each component has a column shared by all
its rows and a row shared by all its columns. For two components,
fix this column in the first and this row in the second. Vary
the other endpoints of the two edits. The product rule $z=\rho$
forces the opposite cross block to be constant, and the same
works in reverse. Conversely the listed conditions give the
required $z$ on every pair of edits, proving sufficiency.

## 3. Equality and asymptotic equality for the determinant

For $e\ne f$, the possible moduli satisfy
$$
 n|(K+K^*)_{ef}|\in
 \begin{cases}
 \{0,3\}&\rho_e=\rho_f,\\
 \{\sqrt3,2\sqrt3\}&\rho_e\ne\rho_f.
 \end{cases}                                                     \tag{4}
$$
Indeed the two summands have ratio in $-\mu_3$ in the first
case and in $\mu_3$ in the second, since
$(\rho-1)/(\bar\rho-1)=-\rho$.
Always $|(KK^*)_{ef}|\le3t/n^2$.

Suppose $0<t<n$ and equality holds, so
$K+K^*+KK^*=(c-1)I$. Within each multiplier class the rows of
$K$ are mutually orthogonal by (4). If both classes occur,
the absolute inner product of two normalized rows from opposite
classes is $n/(\sqrt3\,t)$. Projecting a row onto the other
class shows that each class has at most $3(t/n)^2<3$ members.
Then $t\le4$. If $n\ge6$ the same bound is now at most $4/3$,
so $t\le2$, contradicting $3(t/n)^2\ge1$. For $n=3,t=2$ the
claimed equality would require $|\det Y|^2=12$, whereas subtracting
the first row from the others gives a determinant divisible by
$(1-\omega)^2$ and hence a squared modulus divisible by nine.
An order admitting $0<t<n$ here is a multiple of three, by
orthogonality.

We are left with $K+K^*=(-3/n)I$ and $KK^*=(3t/n^2)I$.
The edited positions occupy distinct rows and distinct columns,
since repeated indices give proportional columns or rows of $K$.
Order these rows and columns so the edits are on the diagonal.
For the corresponding submatrix $A$ of $X$ and diagonal change
$L=\operatorname{diag}(d_e)$, we have $nK=A^*L$. The two
identities give
$$
 A^*A=tI,\qquad A^*L+L^*A=-3I .
$$
Thus $A$ and $A+L$ are both Hadamard. Their distance $t$ equals
their order and consists of $t$ singleton rectangles. By the
[minimum trade classification](second-distance.md), $t=1$ or
$t=3$. Conversely the displayed identities follow from the
two Hadamard conditions, giving equality.

Here is a useful stability form. As $n\to\infty$, suppose $p$ tends to a number
strictly between zero and one and $X$ is Hadamard. Then
$r(Y)^2=\exp(-f(p))+o(1)$ **if and only if**
$$
 \|K\|_{\rm op}=o(1)
 \quad\text{and}\quad
 (K+K^*)_{ef}=0\ \text{for all but }o(t^2)\text{ pairs}.         \tag{5}
$$
In particular all but $o(t)$ edits have the same multiplier
$\rho$. On all but $o(t^2)$ pairs one then has
$X_{i_e j_f}X_{i_f j_e}=\rho X_{i_e j_e}X_{i_f j_f}$.

In fact $\operatorname{tr}((I+K)(I+K)^*/c)=t$ and
$c^t=\exp(-f(p))+o(1)$. By applying $x-1-\log x$ to the
eigenvalues, asymptotic equality is equivalent to
$$
 \|K+K^*+KK^*\|_F=o(1).
$$
Here $|1-c|\sqrt t=o(1)$, and vanishing log loss at fixed
mean one is equivalent to vanishing squared deviations, since
each eigenvalue must first be close to one.
Within either multiplier class the nonzero off-diagonal entries
of $K+K^*$ have modulus $3/n$, exceeding $3t/n^2$ by a fixed
multiple of $1/n$. Consequently there are only $o(t^2)$ such
entries there. The two principal blocks of $KK^*$ therefore
have Frobenius norm $o(1)$, including the diagonals. If $U,V$
are the two sets of rows, the cross block satisfies
$\|UV^*\|_F^2\le\|UU^*\|_F\|VV^*\|_F$ by Cauchy–Schwarz on
$U^*U,V^*V$. Hence $\|KK^*\|_F=o(1)$, giving both parts of
(5) by (4). Conversely (5) gives the displayed norm bound since
$\|K\|_F=\sqrt3\,t/n$. The statements on phases follow from
(4) and the formula for $K$.

## 4. Starting near equality in Hadamard's inequality

Suppose $r(X)\to1$ and $t=O(n)$. Then
$$
 q(Y)\ge f(p)-o(1),\qquad r(Y)^2\le\exp(-f(p))+o(1).            \tag{6}
$$
In fact $A=XX^*-nI$ has $\|A\|_F=o(n)$ by the log loss
argument of Section 3. In the [energy expansion](separation.md)
all terms involving the two initial Gram errors are $o(n^2)$.
Use $\|D\|_F^2=3t=O(n)$, $\|X\|_{\rm op}=O(\sqrt n)$ and
$\|X^*X-nI\|_F=\|A\|_F$. This proves the first bound.

For the second we can restrict to a subsequence with $r(Y)$
bounded below by a positive constant, since otherwise there
can be no violation bounded away from zero. The singular values
of both $X/\sqrt n$ and $Y/\sqrt n$ are bounded above and away
from zero, again by bounded log loss. Thus
$$
 M=YX^*/n=I+DX^*/n+A/n,\qquad
 \|M^{-1}\|_{\rm op}=O(1),\qquad \|M-I\|_F=O(1).
$$
In particular $\|M^{-1}-I\|_F=O(1)$. Since $\operatorname{tr}A=0$,
the correction $B=M^{-1}A/n$ has $\operatorname{tr}B=o(1)$
and $\|B\|_F=o(1)$. It follows that
$\log|\det(I-B)|=o(1)$ by the power series, since
$|\operatorname{tr}B^k|\le\|B\|_F^k$ for $k\ge2$.
Consequently
$$
 r(X)r(Y)=|\det M|=(1+o(1))|\det(I_t+K)|.
$$
The row norm argument now proves (6).

In particular (2) holds even if the starting matrix only has
$r(X)\to1$ and the last matrix is at distance at least $n/2$
from the first. Every such path visits distance $\lfloor n/2\rfloor$.
For distinct exact endpoints the [distance lower bound](second-distance.md)
is $n$.

## 5. Constructing the paths from the inverse theorem

Take any pair $X,Z$ from Theorem 2 with $d(X,Z)/n=R\to1$
strictly from above. For large $n$ the
[inverse theorem](second-distance.md) applies. It gives $m$
rectangles of common area $a$ and a single change multiplier
$\rho$. Put $\lambda=n/a$, so $R=m/\lambda$.
Necessarily $m\to\infty$, since bounded $m$ allows only
finitely many ratios $4mj^2/(m^2+3j^2)$ and $R>1$.
In particular $a/n=1/\lambda\to0$.

Simultaneously rephase both matrices so that $X$ is one on
all the rectangles. We recall the compression in Section 3 of
that theorem. In
orthonormal bases of the row and column spaces of the changes,
$X$ acts by $\sqrt a B$, where
$$
 B=I+\bar\rho C,\qquad BB^*=\lambda I,\qquad
 C=C^*,\quad C_{ii}=0,\quad |C_{ij}|\le1.
$$
These spaces are mapped onto one another, as are their orthogonal
complements. Completing any subset $S$ of rectangles adds
$\sqrt a(\rho-1)P_S$ on the indicated spaces and has no effect
on their complements. Here $P_S$ is the diagonal projection onto
$S$. The modulus bound on $C_{ij}$ uses the shorter of the two
row groups in the estimate by block averages, followed if needed
by conjugation.

In this compression the Gram error is supported exactly across
the cut, up to zero entries. Indeed on $S\times S$ the Gram is
unchanged because the full switch preserves it, and the block on
$S^c\times S^c$ is unchanged as well. Across the cut it is given
by $a(\rho-1)(B^*)_{S,S^c}$. Thus with $k=|S|$ and $p=k/\lambda$,
$$
 q(Y)=\frac{3}{\lambda^2}
       \sum_{i\in S,j\notin S}|C_{ij}|^2
 \le\frac{3k(m-k)}{\lambda^2}=3p(R-p).                         \tag{7}
$$
This differs from the lower bound $f(p)$ by $o(1)$ uniformly.
The normalized Gram error has operator norm at most
$\sqrt{3/\lambda}$ since $\|B\|_{\rm op}=\sqrt\lambda$.

Visit the rectangles in any order, finishing each before starting
the next. Within each rectangle directly edit its entries one
at a time in any order. The normalized matrix $Y/\sqrt n$
moves by at most $\sqrt{3/\lambda}$ in Frobenius norm during
that rectangle. Its operator norm stays bounded, so the normalized
Gram changes by $o(1)$ in Frobenius norm. The value of $p$ changes
by at most $1/\lambda$. Thus $q(Y)=f(p)+o(1)$ throughout the
path, and the normalized Gram error still has operator norm $o(1)$.
For its eigenvalues $x_i$ we have $\sum_i x_i=0$ and
$\sum_i x_i^2=2q(Y)=O(1)$. Taylor expansion uniformly gives
$$
 \log r(Y)^2=\sum_i\log(1+x_i)=-q(Y)+o(1).
$$
This proves (3). Every edit was at a different site, giving
shortest paths.

## 6. Existence and the exact fractions

The [distance construction](exact-lift.md), Section 1, provides
sequences of pairs with $R>1$ tending to one. They can be made
inequivalent by [preserving the distance after minimizing over
equivalences](equivalence-distance.md) and choosing minimizing
representatives. The paths of Section 5 then also have minimum
possible length among representatives of the two classes.

For any prescribed rational $0<p<1$, the orders of such a sequence
can be made divisible by its denominator $b$. To see this, choose
a ternary Hadamard matrix $F$ of some order $l$ divisible by $b$.
The [rectangular lifting theorem](rectangular-lift.md) with the
single entry one and scale $b$ provides such an order $l=bh^2$.
Form $F\otimes X$ and replace all blocks in its first block
column by the same scalar multiples of $Z$ in place of $X$.
The new matrix is Hadamard by column orthogonality of $F,X,Z$.
Both the order and the distance are multiplied by $l$. If desired
one can preserve this ratio on equivalence classes as before.
Now use (3) at the integer step $pn$ of each path, with $n$
denoting the new order. This proves the exact supremum in
Theorem 1. Strictness for every finite order follows from
$\log c<c-1$ when $0<t<n$.

Finally let $p\ge1$ be rational. Use the [same existence theorem](exact-lift.md)
to take exact pairs with normalized distance tending to $p$ from
above, again ensuring divisibility by its denominator. For example
approximate $p+2/i$ within $1/i$ as $i$ grows. Starting at the
first endpoint, make $pn$ of the prescribed edits. The resulting
matrix differs from the second endpoint by only $o(n)$ edits.
This costs $o(1)$ in Frobenius norm after dividing the matrix by
$\sqrt n$. Thus $q(Y)=o(1)$ and $r(Y)\to1$ by the argument of
Section 5. Attaining zero energy or determinant ratio one is
precisely exact orthogonality, proving the last assertion.

For distance minimized over equivalences, choose representatives
realizing that distance. This transfers the bounds immediately.
For sharpness, all the exact pairs used above may be taken with
minimal representative distance, by the enlargement already
described. Along a shortest path between such representatives,
the distance on classes from the first endpoint after $t$ steps
is exactly $t$. Otherwise the triangle inequality with the
remaining steps would shorten the distance on classes between
the endpoints. This proves sharpness of both profiles on classes.
For the exact
energy minimum at $0<p<1$, take a whole row scaling in order
$l$ divisible by $b$. The first enlargement in the
[equivalence proof](equivalence-distance.md) repeats the changed
row in nine rows at a single block column, and the second repeats
each of the affected columns $D$ times on that row group.
The lifted difference is therefore still a single rectangle,
now of height nine and width $lD$, with rank-one initial entries
and a common multiplier. Change just $plD$ entire columns of this
rectangle. This is a segment of a shortest path on classes and
gives energy equality by Section 2.
