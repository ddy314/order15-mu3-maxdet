# Pure-colour supports without isolates at order 51

Let $H$ be a matrix of order 51 over the third roots of unity. Suppose
that the rows are all one colour and the columns are all one colour,
in the sense of [§3.2 of the paper](../../paper/paper.tex). Write

$$
HH^*=51I+3T,\qquad H^*H=51I+3S,\qquad TH=HS.
$$

The two Hermitian matrices $T,S$ have zero diagonal and Eisenstein
integer entries. A support joins two indices when the corresponding entry
is nonzero. An edge has weight equal to the squared modulus of the entry.
Each side has the same total weight $q=Q/9$, with $Q$ the energy of $H$.

**Theorem.** If neither support has an isolated vertex then $Q\ge351$.

We use a column in an isolated pair to transport spectral information
to every component on the other side. A row moment then limits the
possible degrees. The last step exploits the small subspace of
alternating vectors on the hexagons.

## 1. Both sides contain many pairs

Suppose $q\le38$. Put $b=51-q\ge13$. A component on $a$ vertices costs
at least $a-1$, with equality only for a tree of unit edges. Hence
there are at least $b$ such trees on each side.

Reduce $TH=HS$ modulo $1-\omega$. Since $H$ becomes all ones, every row
sum of $T$ and every column sum of $S$ has a common residue
$\epsilon=\pm1$ determined by any unit leaf. Unit entries are in
$\pm\mu_3$, with the sign giving their residue. Every leaf edge is a
unit, since the intertwining identity at a leaf on one side and a unit
leaf on the other equates the moduli. In particular a degree-two vertex
with unit edges has both signs $-\epsilon$ and cannot meet
a leaf. A unit star with $a$ leaves has $a\equiv1\bmod3$.

**At least one side has a unit pair.** Otherwise every unit tree has
at least five vertices. Indeed a nonstar has two different neighbours
of leaves at the ends of a longest path, both of degree at least three,
so needs at least six vertices. But $5b>51$.

**Both sides have many pairs.** For $i$ in a unit pair of $T$ one has
$T^2e_i=e_i$. As $H^*T=SH^*$, the vector $H^*e_i$ is a full-support
vector for eigenvalue 1 of $S^2$. Thus $S$ has no unit star with more than one leaf, since
the square on such a star has only zero and the leaf count as eigenvalues.
It follows that $S$ has at least $2b$ distinct neighbours of leaves.
Each of its unit trees supplies at least two, including the unit pair.

No two leaves of $T$ can have a common neighbour. Otherwise their rows
in $TH$ are proportional, so by $TH=HS$ their rows in $H$ are proportional
with the same factor on all neighbours of leaves of $S$. Those two
orthogonal ternary rows agree up to a fixed phase in exactly 17 positions,
fewer than $2b$. Every unit tree of $T$ larger than a pair would have
such twin leaves. Indeed the neighbour of an endpoint of a longest
path must have degree at least three, and all its branches outside that
path are single leaves. Therefore $T$ has at least $b$ unit pairs,
and the same argument applies in reverse.

## 2. What a pair sees in the opposite support

For a column index $j$ in a unit pair of $S$, the vector $He_j$ belongs
to $\ker(T^2-I)$. Thus two different rows of $H$ cannot be forced
proportional on all these columns if their mutual edge has weight at
most one or is absent. Indeed they would agree after rephasing in at
least 20 positions. Their inner product has modulus at most 3, so at
most 19 agreements are possible by taking its real part.

We will need a restriction on components that are cycles of unit
edges. On a bare cycle all edges have sign $-\epsilon$. Remove their third-root
phases successively along the infinite periodic path covering the cycle.
A vector carried around the cycle of length $a$ then obeys
$x_{i+a}=\eta x_i$ for a fixed $\eta\in\mu_3$ coming from the product
of the phases. At eigenvalue $\lambda=\pm1$ of $\epsilon T$ we have
$x_{i-1}+x_{i+1}=-\lambda x_i$, whence $x_{i+3}=\lambda x_i$.
Thus every vector from an opposite pair has period six in these
coordinates. Unless $a$ divides six, vertices six steps apart are
distinct and proportional on every opposite pair. Hence $a=3$ or 6,
and $\eta=1$ since $\eta^{6/a}=1$. Each cycle can therefore be
normalized to have all edges $-\epsilon$.

## 3. A moment bound controls every edge and weighted degree

Write $d_i=(T^2)_{ii}$ and $d'_j=(S^2)_{jj}$ for the weighted
degrees. Both sides have total excess over one

$$\Delta=\sum_i(d_i-1)=\sum_j(d'_j-1)=2q-51\le25.$$

Put $u=TH=HS$. For any row $i$ of weighted degree $d$,
$|u_{ij}|\le\min(d,d'_j)$ by the triangle inequality. Squaring the
norm of the whole row gives

$$
51(d-1)+3(T^3)_{ii}=\sum_j(|u_{ij}|^2-1)
\le(d+1)\Delta. \tag{1}
$$

We use two refinements. If $|u_{ij}|^2\le d^2-d+1$ throughout the row,
the upper bound improves to $d\Delta$. Indeed use $(d'_j)^2$ when
$d'_j<d$ and the new bound otherwise. This improvement applies whenever
the row contains unit edges with mixed signs and no other edges. With
$a$ positive and $d-a$ negative edges the squared modulus is at most
$d^2-a(d-a)$ since cross-sign products have real part at most $1/2$.

**No nonunit edge.** Suppose the row contains such an edge. Then
$d\ge4$ by the leaf rule. The sum of moduli is at most
$d-(3-\sqrt3)$, since a nonunit costs at least three. The improved
bound applies. Let $B$ be the weight of ordered edges between neighbours
of $i$. Their excesses pay for $B$ and also for at least two more
units from their incident weights to $i$ above one. Thus
$B\le\Delta-(d-1)-2\le24-d$. Cauchy–Schwarz over ordered pairs of
distinct neighbours gives

$$
|(T^3)_{ii}|^2\le(d^2-\sum_k|T_{ik}|^4)B
\le(d^2-d-6)(24-d).
$$

But (1) with the improved bound implies $26d-51\le3|(T^3)_{ii}|$.
This is impossible, since for $x=d-4\ge0$ the squared difference is

$$
(26d-51)^2-9(d^2-d-6)(24-d)
=9x^3+559x^2+1550x+1729.
$$

**No degree above five.** With all edges unit we have

$$|(T^3)_{ii}|\le\min\{d(d-1),\Delta-(d-1)\},$$

since the ordered edges among the neighbours now each contribute at
most one. Hence $54(d-1)\le(d+4)\Delta$ and $d\le5$.

## 4. Only cycles and pairs remain

By (1) a vertex of degree $d=3,4,5$ requires
$(51-3d)(d-1)\le(d+1)\Delta$.
In each case the left side exceeds $d\Delta$, so signs must be uniform.
The common nonzero residue excludes 3 and forces signs
$\epsilon$ at degree 4 and $-\epsilon$ at degree 5.

A degree-five vertex would require $204+3(T^3)_{ii}\le150$, hence
at least nine edges among its five neighbours. All these neighbours
have degree 5 or 2 by the signs, and a degree-two neighbour would allow
at most seven such edges. This gives at least six degree-five vertices
costing 24 excess. By oddness $\Delta=25$ and the remaining unit
of excess must belong to a lone degree-two vertex, which has no possible
neighbours. Thus degree 5 is impossible.

Now degree-two vertices lie on disjoint cycles by the signs, with total
size divisible by three by §2. The other contributions to $\Delta$
are also divisible by three. Thus $\Delta\le21$ since it is odd and
at most 25. This excludes degree 4 by (1), since $117>5\cdot21$.

## 5. Alternating sums on hexagons finish the lower bound

Thus every degree is at most two. By §2 each support consists of unit
pairs, triangles and hexagons. Normalize the pairs to sign $\epsilon$, the cycles to
$-\epsilon$. Write their counts as $k,t,h$. They agree on both sides.
Indeed $\epsilon T$ and $\epsilon S$ are isospectral, and on a pair
the eigenvalues are $1,-1$, on a triangle $1,1,-2$, and on a hexagon
$1,1,-1,-1,2,-2$.

We have $\Delta=3t+6h=51-2k$, so $t$ is odd. In the determinant of
$51I+3T$, the eigenvalues $54,48,57,45$ have 2-adic valuations
$1,4,0,0$. The multiplicity of 54 has parity $k$. Since this determinant
is an Eisenstein norm, the valuations at 2 and 5 must be even. For
either prime, divisibility of $a^2-ab+b^2$ forces divisibility of
both coordinates, since the residue field has no nontrivial cube root.
Thus $k$ is even. With $\Delta\le25$ we get $\Delta=3$ or 15, so
$h\le2$.

If $h>0$, the eigenspaces for 2 of $\epsilon T,\epsilon S$ have
orthogonal bases given by the alternating sign vectors on their hexagons.
In the corresponding normalized bases $H$ restricts to an $h\times h$
matrix $B$ satisfying $BB^*=(51+6\epsilon)I$. Every entry of $B$ is an
alternating sum of six third roots. Indeed the image of an unnormalized
alternating vector is a combination of the other unnormalized alternating
vectors, and each coefficient is read at a single positive coordinate.
Each such sum has squared modulus at most 27 by pairing three differences.
Two entries cannot reach 57. To reach 45 two Eisenstein norms, both
divisible by 3 and at most 27, would have to be 18 and 27 or 21 and 24.
Both 18 and 24 have odd 2-adic valuation. Hence $h=0$.

Only $t=1$ or 5 triangles remain. For $\epsilon=1$ the valuation at 5
is $t$, impossible. For $\epsilon=-1$ the eigenvalue 57 is supported
on triangle constants. The same argument in constant bases gives
a $t\times t$ matrix with row squared norms 57, each entry a sum of
three third roots. But $9t\le45$. This contradiction proves
$q\ge39$, equivalently **$Q\ge351$**.
