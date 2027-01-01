# Which random deletions actually create new completions?

Let $H$ be any $BH(n,3)$, with rows $b_1,\ldots,b_n$.
Choose a uniform $t$-subset $T$ of rows to delete. A completion
puts back $t$ ternary rows orthogonal to one another and to all
retained rows. We identify completions differing only in the
order and third-root scalings of the added rows.

Call a triple of distinct indices **closed** if the entrywise
product $b_i b_j b_k$ is constant. A pair determines at most
one such triple, by orthogonality. Write $\ell$ for the number
of closed triples in the entire matrix and $L$ for the number
in $T$.

**Theorem.** Uniformly in $H$, if $t=o(n^{2/5})$, with probability
$1-o(1)$ the following assertions hold together.

* The $L$ deleted closed triples are pairwise disjoint.
* Every ternary row orthogonal to the retained rows lies on a
  deleted row line or in the span of one of these triples.
  There are exactly $t+6L$ possible lines.
* There are exactly $3^L$ completions. Each choice consists
  of one of three triples of lines in each of these mutually
  orthogonal three-dimensional spaces, with all other deleted
  lines unchanged.

In particular if $t\sim c n^{1/3}$ with $c>0$ and $6\ell/(n(n-1))\to\alpha$,
then
$$
 L\ \Longrightarrow\ {\rm Poisson}(\alpha c^3/6),\qquad
 \Pr(\text{unique completion})\longrightarrow e^{-\alpha c^3/6}.
                                                                    \tag{1}
$$
The worst limiting probability of unique recovery, $e^{-c^3/6}$,
is attained by the ternary Fourier matrices. Near equality forces
agreement with a Fourier matrix on almost all rows, up to the
usual equivalences. Section 6 makes this last statement quantitative.

The [matching formula](forest-square-root.md) allows
intersecting triples and extends the classification to
$t=o(\sqrt n)$. In particular it gives the first correction
to $3^L$ at the scale $n^{2/5}$.

The [random recovery bound](deletion-rigidity.md) also covers
partial orthogonal arrays. For full matrices we can describe
the ambiguity itself, because products of two rows have an exact
expansion in the conjugate row basis.

## 1. A symmetric tensor and its large entries

Use the normalized inner product $\langle f,g\rangle
=n^{-1}\sum\overline f g$ on functions on the columns. Set
$$
 c_{ijk}=\frac1n\sum_x b_i(x)b_j(x)b_k(x).
$$
Then $c_{iii}=1$, entries with exactly two equal indices
vanish, and for fixed $j$ the matrix $(c_{ijk})_{i,k}$ is
unitary. It gives the change of orthonormal bases from the
rows multiplied by $b_j$ to the conjugate rows.

Fix $\eta=10^{-3}$. Call a triple of distinct indices large
if $|c_{ijk}|\ge\eta$. Every pair is in at most $\eta^{-2}$
large triples. Every vertex therefore belongs to $O(n)$ of
them and there are $O(n^2)$ in total. Constants may depend on
$\eta$. Put $p=t/n$. The expected number of pairs of large
triples in $T$ sharing one or two vertices is
$$
                O(n^3p^5+n^2p^4)=o(1).                         \tag{2}
$$
We may therefore work with disjoint large triples in $T$.

Index a matrix $M$ by $i\in T$ and **ordered** pairs $j,k\in T$,
$j\ne k$, with entries $c_{ijk}$. Write $M_0$ for this matrix
with all large entries set to zero. We claim that with probability
$1-o(1)$,
$$
                        \|M_0\|_{\rm op}\le 1/100 .              \tag{3}
$$
The small operator norm is essential. The sum of squares
of its entries need not tend to zero in this range.

First consider the off-diagonal part of $MM^*$. For $i\ne h$,
condition on their selection. On unordered pairs avoiding
$i,h$ put $a_{jk}=c_{ijk}\overline{c_{hjk}}$. The weights
incident with any fixed $j$ sum to zero by unitarity.
Terms using $i,h$ or a repeated pair index would vanish anyway.
Set $A=\sum_{j<k}|a_{jk}|^2$. The sum of $a_e\bar a_f$ over
ordered pairs of edges sharing exactly one vertex is $-2A$
by the zero sums. The corresponding sum for disjoint edges
is $A$, since the total sum is zero.

Let $q_l$ be the conditional probability that $l$ specified
additional vertices belong to $T$. It is at most $p^l$.
Consequently
$$
 \mathbb E\bigl(|(MM^*)_{ih}|^2\mid i,h\in T\bigr)
   =4(q_2-2q_3+q_4)A\le8p^2 A .
$$
Summing $A$ over $i,h$ gives at most $n^2$, by
$\sum_i |c_{ijk}|^2=1$. Including the selection of $i,h$,
the expected squared Frobenius norm off the diagonal is
$O(n^2p^4)=o(1)$. Empty cases with fewer than two choices
are immediate.

Write $M_1=M-M_0$. On the disjointness event $M_1M_1^*$
is diagonal and $\|M_1\|_{\rm op}\le\sqrt2$. The squared
Frobenius norm of $M_0$ on the columns meeting $M_1$ has
expectation $O(n^2p^4)$. Indeed for each of $O(n^2)$ possible
large triples and each of its ordered pairs the sum of squares
over a fourth index is at most one. Thus $M_1M_0^*$ tends to
zero in Frobenius norm in probability. The same is now true
for the off-diagonal part of $M_0M_0^*$.

For the diagonal put
$d_i=\sum_{j<k}|(M_0)_{i,jk}|^2$ with all indices in $T$.
The sum of products of weights from **distinct** pairs in
these squares $d_i^2$, summed over $i$, has expectation
$O(n^3p^5+n^2p^4)$. Without the selection, for each fixed
$i$ the sum of weights is at most $n$ and for fixed $i,j$
it is at most one over $k$. These bounds give the two terms
according as the pairs are disjoint or meet. A repeated
pair contributes at most $\eta^2$ times its weight. Thus
simultaneously $d_i^2\le\eta^2d_i+o(1)$ with probability
tending to one. The diagonal of $M_0M_0^*$ is $2d_i$, proving
(3) by the off-diagonal estimate.

## 2. Two tests for up to three large triples

We record two more events of probability $1-o(1)$. Both hold
simultaneously for every set $C\subseteq T$ that is the union
of $r=1,2,3$ disjoint large triples in $T$. Use $P_I$ for the
orthogonal projection onto the span of $\{\bar b_i:i\in I\}$.

First, for $f$ in the span of $\{b_i b_j:i,j\in C\}$ we have
$$
 \|P_{T\setminus C}f\|\le\frac1{100}\|(I-P_C)f\|.               \tag{4}
$$
Indeed, condition on a fixed such $C$ being selected. Project
the product span off $P_C$ and take an orthonormal basis of
the resulting space, of dimension at most 81. The expected
sum of squared norms of the projections of these basis
vectors onto $P_{T\setminus C}$ is at most $81p$, by uniform
sampling in the remaining conjugate basis. By Markov's
inequality and the Frobenius bound on the operator norm,
the conditional probability of failure is $O(p)$. Summing
over choices of $C$ gives
$$
 O\left(p\sum_{r=1}^3(n^2p^3)^r\right)=o(1),                   \tag{5}
$$
since $p(n^2p^3)^3=t^{10}/n^4$.

Second, put $\phi_{ij}=b_i\bar b_j$. If $i,j\in C$ lie in
different triples, and $k,l\in C$ with $(k,l)\ne(i,j)$, then
$$
       |\langle\phi_{ij},\phi_{kl}\rangle|\le 1/1000 .           \tag{6}
$$
We detail the count, since no randomness of the matrix is
assumed. The case $k=l$ gives zero. Common first or second indices also give zero by
orthogonality. Reversing the pair also gives zero, using
$b_i^2=\bar b_i$. For the other cases look at the factors
$\bar b_i b_j b_k\bar b_l$. A repeated index with equal signs
reduces to a single factor by the same identity. There is
a triple contributing one or two distinct indices to this
product, each with exponent $1$ or $-1$. Indeed $i,j$ lie
in different triples and neither can cancel.

Fix all other triples. For the chosen triple with one index
in the product, the sum of squared correlations over that
index is one by Parseval, as the remaining product has
modulus one. It extends to $O(n)$ possible large triples.
For two distinct indices, fix one and use Parseval on the
other. There are $n$ choices for the fixed index and each
pair extends in $O(1)$ ways. Thus in either case the sum of
squares over that triple is $O(n)$. All assignments of the
four positions to the $3r$ indices cost only a constant factor.
The expected sum of squares over selected configurations is
therefore
$$
 O\left(n^{-1}\sum_{r=2}^3(n^2p^3)^r\right)=o(1).
$$
This proves (6).

## 3. A ternary row must lie in one triple or on one line

From now on assume disjointness and (3), (4), (6). They are
properties of $T$ alone. Let $w$ be a ternary row orthogonal
to the retained rows. Write
$$
 w=\sum_{i\in T}x_i b_i,\qquad \sum_{i\in T}|x_i|^2=1.
$$
Because $w^2=\bar w$ entrywise, projection onto the conjugate
row basis gives
$$
 \bar x_i=x_i^2+\sum_{j\ne k}c_{ijk}x_jx_k,\qquad i\in T.       \tag{7}
$$
Partition $T$ into its large triples and the remaining
singletons. We may assume $w$ lies on no single row line.
For a singleton $i$, (3) and (7) give
$$
 |x_i|(1-|x_i|)\le (1-|x_i|^2)/100,
$$
since terms involving $i$ on the right of the sum vanish.
In particular $|x_i|<1/2$.

Let $C$ be the union of those triples on which the coefficient
vector has norm strictly greater than $1/2$. There are at most
three. Write $w=w_C+z$ for the split into the terms on $C$
and outside, and set $\rho=\|z\|$. Project $w^2=\bar w$ onto
the conjugate rows outside $C$ in $T$. The left and right
sides must have norm $\rho$. We bound the square in three parts.

* By (4), $w_C^2$ contributes at most
  $\|(I-P_C)w_C^2\|/100\le5\rho/100$.
  Indeed $\|w_C\|_\infty\le3$ because $|C|\le9$, so
  $\|w_C^2-w^2\|\le4\rho$ and
  $\|(I-P_C)\bar w\|=\rho$. The assertion is automatic
  if $C$ is empty.
* From each remaining part $D$ of the partition take the square
  of its sum $w_D$, projected just to the conjugate rows in $D$.
  It has norm at most $\sqrt3\|w_D\|^2\le(\sqrt3/2)\|w_D\|$,
  since $\|w_D\|_\infty\le\sqrt3\|w_D\|$. These projections
  have mutually orthogonal ranges, giving at most
  $(\sqrt3/2)\rho$ in total.
* All remaining terms have distinct input indices with at least
  one outside $C$. If all three indices were a large triple,
  the term would have been counted in the preceding part.
  For input pairs in different parts, (3) bounds the contribution
  by $\sqrt2\rho/100$, since the squared coefficient norm is
  at most $1-(1-\rho^2)^2\le2\rho^2$. For pairs in the same
  part outside $C$ we still have the projections to other parts. Applying
  $M_0$ to these pairs and then subtracting the projections
  to their own parts costs at most $2\rho^2/100$. For the
  subtracted terms use the direct sum of the restrictions of
  $M_0$ to each part, of norm at most $1/100$.

Thus $\rho\le(5/100+\sqrt3/2+(\sqrt2+2)/100)\rho<\rho$
if $\rho>0$. Hence $\rho=0$.

If two triples of $C$ occurred, take the largest coefficients
$x_i,x_j$ in two different triples. Then $|x_i x_j|>1/12$.
Taking the inner product of $|w|^2=1$ with $\phi_{ij}$ and
using (6) gives $|x_i x_j|\le\|x\|_1^2/1000\le9/1000$,
a contradiction. This leaves just one triple.

## 4. Exactly which triples work?

Divide the three rows pointwise by the first. They become
$1,u,v$ with $\mathbb E u=\mathbb E v=\mathbb E u\bar v=0$
for a uniform column. Fourier inversion on $\mu_3^2$ says
that the probability at $(u,v)$ depends only on $uv$.
Indeed the only characters besides the constant with possibly
nonzero mean are $uv$ and its conjugate. Hence for any occurring
value $s$ of $uv$, all three pairs $(u,s\bar u)$ occur.

Let $A+Bu+Cv$ be ternary. On the three pairs for $s$, squaring
this expression and comparing the constant term with that of
its conjugate gives $\bar A=A^2+2BCs$. If the triple is not
closed then at least two values of $s$ occur, so $BC=0$.
Taking the other rows in turn as the first gives $AC=AB=0$.
There is only one nonzero coefficient.

For a closed triple, the span after division consists of all
functions of the single balanced coordinate $u$. There are
$3^3/3=9$ ternary lines. In three coordinates any one ternary
line has exactly two orthogonal ternary neighbours, which are
orthogonal to each other. After scaling to the all-ones line
these are represented by $(1,\omega,\omega^2)$ and
$(1,\omega^2,\omega)$. Thus the nine lines split into three
orthogonal bases, with no orthogonal pairs across bases.
Every closed triple is large. Different deleted triples lie in
orthogonal spaces. All lines outside them must be used in a full
completion, and each triple contributes three independent
choices of basis. This proves both counts.

## 5. The critical window

At $t\sim c n^{1/3}$ each fixed list of $r$ disjoint closed
triples is selected with probability $(t)_{3r}/(n)_{3r}$, where
$(x)_a=x(x-1)\cdots(x-a+1)$. The number of such ordered lists
is $\ell^r+O_r(n^{2r-1})$ by the pair property. Their
contribution to the $r$-th factorial moment tends to
$(\alpha c^3/6)^r$.

For the other lists, start with a pair of distinct intersecting
triples. Its total expected count is $O(n^3p^5)=o(1)$.
After any bounded number of triples have been specified, the
conditional expected number of further selected triples is
$O_r(n^2p^3+np^2+p+1)=O_r(1)$, by counting those sharing
zero, one, two or three previously used indices. Thus intersecting
lists contribute $o(1)$ for each fixed $r$. The factorial moments
give the Poisson law (1).

## 6. Stability of the worst case

Let
$$
 \varepsilon=\frac{n(n-1)-6\ell}{n^2}.
$$
If $\varepsilon<1/32$ then $n$ is a power of three and, up
to row and column permutations and third-root scalings, $H$
agrees with the Fourier matrix of $\mathbb F_3^{\log_3 n}$
on at least $(1-8\varepsilon)n$ entire rows.

Normalize each row to one in the first column and take its
exponents as an element of $\mathbb F_3^n$. Let $A$ be the
resulting set of $n$ distinct vectors. A pair $a,b\in A$
succeeds if $-a-b\in A$. All equal pairs succeed, and the
other successful pairs are the six orderings of two indices
from each closed triple. The fraction of failures is exactly
$\varepsilon$.

Let $B\subset A$ consist of the vectors $a$ for which the
reflection $x\mapsto-a-x$ takes at most $n/8$ elements of
$A$ outside $A$. Then $|B|\ge(1-8\varepsilon)n$. Composing
two such reflections shows that for each $h\in B-B$ we have
$|A\cap(A+h)|\ge3n/4$. For a difference $u$ of two such $h$
the overlap is still at least $n/2$. Thus
$$
 |B\cap(B+u)|\ge n/2-16\varepsilon n>0 .
$$
It follows that $V=B-B$ is closed under subtraction and hence
is a vector space. Summing the overlap bound $3n/4$ over $V$
gives $|V|\le4n/3$, and $|V|\ge |B|>3n/4$.

Each column defines a character of $V$ by evaluation followed
by the map $a\mapsto\omega^a$. Every nonzero element of $V$
is a difference of distinct rows, so the sum of those
characters vanishes there by orthogonality. Character inversion
now says each character occurs exactly $n/|V|$ times.
Consequently $|V|=n$ and every character occurs once.
Translating $B$ into $V$ is a column scaling. Thus these
rows agree with distinct Fourier rows as claimed.

Conversely a Fourier matrix has every triple determined by a
pair closed under the rule $a,b\mapsto-a-b$. If a matrix agrees
with it on all but $\delta n$ rows, at most $3\delta n^2$
ordered pairs lose their prescribed third row or one of their
two inputs. This proves the converse at the level of limiting
densities.
