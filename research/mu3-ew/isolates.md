# Isolated vertices force short relations at order 51

Let $H$ have order 51 and entries in $\mu_3=\{1,\omega,\omega^2\}$.
Suppose that both colourings are pure and that both the row and column
supports have an isolate. Put

$$
HH^*=51I+3T,\qquad H^*H=51I+3S,\qquad
U=Q(H)/9=\sum_{i<j}|T_{ij}|^2=\sum_{i<j}|S_{ij}|^2.
$$

Thus $T,S$ are Hermitian over the Eisenstein integers with zero
diagonal, and $TH=HS$. Their supports join indices with nonzero
off-diagonal entries. Let $v,v'$ be the numbers of nonisolated
vertices in these supports. Use weighted degrees
$d_i=\sum_j |T_{ij}|^2$, and similarly $d'_j$.

**Theorem.** If $Q(H)<351$ then both $v,v'\le25$, and every
nonisolated vertex has weighted degree at least three. These
possibilities are excluded in the [small-support proof](small-support.md).

## 1. Projection and equal rows

We have $U\le38$ by integrality. Dephase an isolated row and an
isolated column to ones. Then $T{\bf1}=S{\bf1}=0$ by intertwining.
Neither support is empty, since $51^{51}$ has odd valuation at the
inert prime 17 and so cannot be an Eisenstein norm. All active
vertices have at least two neighbours, whence $v,v'\le38$.

Write $r'=51-v'\ge13$. Let $Y$ be the isolated columns of $H$ and
write $p_i$ for its rows. Then $Y^*Y=51I$, $TY=0$, and
$P=YY^*/51$ is an orthogonal projection of constant diagonal $r'/51$.
Any class of $a$ equal rows of $Y$ satisfies $ar'\le51$ by compressing
$P$ to those coordinates. Thus $a\le3$.

A vertex of weighted degree two has neighbours $j,k$ with opposite
unit coefficients, so $p_j=p_k$. There are exactly
$17+2\operatorname{Re}T_{jk}$ agreements between rows $j,k$ of $H$,
by taking the real part of their inner product. Thus

$$
2\operatorname{Re}T_{jk}\ge r'-17. \tag{1}
$$

## 2. More than seventeen isolates

Suppose $r'>17$. Equal-row classes in $Y$ have size at most two.
The neighbours of any degree-two vertex are adjacent by (1). They
both have weighted degree at least three, since another degree-two
vertex in that triangle would give three equal rows of $Y$.

Let $\ell$ be the number of vertices of weighted degree two, $h=v-\ell$,
and $p$ the number of different neighbour pairs they give. These pairs
are disjoint because they are equal-row classes. Each pair $j,k$ needs
at least two edges going to high-degree vertices outside the pair.
Indeed add rows $j,k$ of $TY=0$. Every degree-two neighbour contributes
zero because its coefficients to $j,k$ cancel. The pair contributes
$2\operatorname{Re}T_{jk}\,p_j$, a nonzero vector. With only one
remaining term its coefficient would be $-2\operatorname{Re}T_{jk}$
by $T{\bf1}=0$, forcing a third copy of $p_j$.

Count the $2\ell$ edges at degree-two vertices and the $p$ edges
inside the pairs. Among the remaining edges, count at least two
incidences per pair and at least three weighted incidences per
unpaired high-degree vertex. Consequently

$$
38\ge U\ge2\ell+p+\tfrac12(2p+3(h-2p))
=\tfrac32v+\tfrac12\ell-p\ge\tfrac43v,
$$

using $p\le\min(\ell,h/2)$. Thus $v\le28$. The same argument on the
opposite side now gives $v'\le28$. In particular $r'\ge23$, so (1)
makes every internal pair edge have weight at least four. Adding
$3p$ to the preceding lower bound gives $v\le25$, and dually
$v'\le25$.

Now $r'\ge26$ excludes even two equal rows by the projection bound.
Hence no degree-two vertex remains on either side. This proves the
theorem whenever either side has more than seventeen isolates.

## 3. A bound on the large degrees

We may now suppose $v,v'\ge34$. Put $M=TH/(1-\omega)=HS/(1-\omega)$.
Then

$$
\sum_j|M_{ij}|^2=17d_i+(T^3)_{ii}. \tag{2}
$$

For a nonisolated vertex $i$, the sum of edge weights among its
neighbours is at most $U-v+1\le8$. Indeed its connected component has
excess of weight over vertex count at most $U-v$, since every other
nontrivial component has nonnegative excess. Extend the star at $i$
to a spanning tree of that component. All edges among the neighbours
lie outside the tree. The corresponding principal submatrix of $T$
has Frobenius norm at most four. Thus $(T^3)_{ii}\ge-4d_i$ by the
quadratic form on $Te_i$, and (2) is at least $13d_i$.

For $d=d_i\ge3$ each active column contributes at most

$$
1+c_d(d'_j-2),\qquad c_d=\frac{d^2/3-1}{d-2}.
$$

In fact, each nonzero coefficient has modulus at least one, so
$|M_{ij}|^2\le\min(d,d'_j)^2/3$ by the triangle inequality.
For $d'_j=2$ use a difference of two third roots to get the
bound one. The displayed estimate follows since $c_k$ is increasing
for integral $k\ge3$. Thus

$$
13d\le v'+c_d(76-2v')\le34+8c_d.
$$

For $d\ge4$ the reverse strict inequality follows by multiplying
by $3(d-2)$, since $31d^2-180d+228>0$ there.
By symmetry both sides now have only degrees two and three, and
all edges are units since each vertex has at least two neighbours.

## 4. Triangles cannot cover the degree-three vertices

**There is at least one degree-three vertex in $T$.** Otherwise its
nontrivial components are cycles. The unit coefficients on consecutive
oriented edges alternate between $\beta$ and $-\bar\beta$ by the zero
row sums. An odd cycle would require a purely imaginary unit. In each
even cycle the two parity classes separately give equal rows of $Y$,
so the length is $2k$ with $2\le k\le3$. Between these classes its
off-diagonal block is $\beta(I-R)$ for a cyclic shift $R$ of order $k$.
The nonzero eigenvalues therefore come in opposite pairs with squares
in $\{3,4\}$, by diagonalizing $R$. Hence $\det(17I+T)$ has odd
valuation at 17, the parity of the nullity of $T$. This contradicts
$|\det H|^2=3^{51}\det(17I+T)$.

At any degree-three vertex the three incident coefficients must be
the three distinct roots with a common sign. For such a vertex $i$,
the bound $v'+2(76-2v')\le50$ and (2) give $(T^3)_{ii}\le-1$,
so $i$ belongs to a triangle.
Moreover the three $Y$ rows at its neighbours have entrywise product
one. Indeed, in each coordinate the three weighted summands in
$TY=0$ must, up to their common sign, be all three roots. In particular
if two of those rows agree, so does the third.

A triangle with one degree-two vertex
is impossible. The two degree-three vertices have the same incident
sign because they share an edge, whereas the degree-two vertex requires
opposite signs. With two such vertices all three rows of
the triangle agree on the isolated columns, and the third neighbour
of the remaining vertex gives a fourth equal row by its triple product
equation. The four triple products on a complete four-set likewise force all
four rows equal. A triangle entirely of degree two would be an odd
cycle component, already excluded by the alternating coefficients.

Two triangles through a degree-three vertex must share an edge. Call
its ends $i,j$ and the nonadjacent tips $k,l$. The triple product
equations at $i,j$ give $p_i=p_j$. The third neighbours of $k,l$ have
this same row, so they must coincide at a vertex $x$. If $x$ has degree two then $p_k=p_l$,
again forcing four equal rows. Otherwise $x$ must lie in a triangle,
impossible since $k,l$ are nonadjacent and saturated.

Thus every degree-three vertex is in exactly one triangle, so its row
in $M$ has squared norm at least 49. The upper bound forces $v'=34$,
and then $152-3v'=50$ also forces $U=38$ by the sharper bound
$4U-3v'$. By symmetry $v=34$. There are $76-68=8$ vertices of degree
three, which cannot form disjoint triangles.
