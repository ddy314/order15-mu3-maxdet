# A bound for small supports at order 51

**Theorem.** In the small-support range of the [isolate theorem](isolates.md)
at order 51, $U\ge39$, or equivalently $Q\ge351$.

Here $H$ has entries in $\mu_3=\{1,\omega,\omega^2\}$,
$HH^*=51I+3T$, $H^*H=51I+3S$, with Hermitian
zero-diagonal Eisenstein matrices $T,S$. Both have isolates and at most
27 active vertices. The weight of an edge is the squared modulus of its
entry. Unless otherwise indicated, degrees sum these weights. A unit
means an element of $\pm\mu_3$. We use the isolate theorem's minimum positive weighted
degree of three. Suppose to the contrary that
$U=\sum_{i<j}|T_{ij}|^2\le38$. Orient $H$ so that the numbers of active
vertices satisfy $v=v(T)\ge v'=v(S)$. Thus $3v\le2U\le76$ and $v\le25$.
The obstruction we will use is

$$
3^{51}\det(17I+T)=|\det H|^2.
$$

Every rational prime congruent to two modulo three occurs in an
Eisenstein norm to even order. Indeed the polynomial of $\omega$ is
irreducible over the field of that order, so divisibility of a norm
forces divisibility of the Eisenstein integer itself.
The determinant is nonzero since $\|T\|_F^2\le76$.
In particular $T\ne0$ by the obstruction at 17.

The proof uses the many isolated columns twice. Their orthogonality
restricts the shortest possible dependencies among their rows. A
three-term dependency then forces three proportional rows in $T$.
After removing all such triples, four-term dependencies control the
remaining matrix. The resulting rectangular blocks are small enough
to evaluate the relevant prime valuations without listing gain graphs.

## 1. The isolated columns as a frame

Let $Y$ consist of the $r=51-v'$ isolated columns, one dephased to
ones. Since $TH=HS$, we have $TY=0$. The projection

$$
P=I-YY^*/51,\qquad P_{ii}=v'/51\le p=v/51
$$

contains $\operatorname{im}T$ in its range. Call a vector in
$\operatorname{im}T$ a relation. We repeatedly use three consequences.

* For any $z\in\operatorname{im}P$, $|z_i|^2\le p\|z\|^2$. Hence no
  nonzero relation uses fewer than three coordinates. Both endpoints
  of an edge of weight $w$ have weighted degree at least $\lceil w/p\rceil$.
* A subspace of relations supported on $a$ coordinates has dimension
  at most $pa$, by taking the trace there. Thus, since $T$ is traceless,
  $2\le\operatorname{rank}T\le pv$ and $v\ge11$.
* If $\Pi$ projects onto such a subspace and $3\nmid r$, then on its
  support we even have
  $$
  \Pi_{ii}\le p-(51-a)/51^2 .
  $$
  Indeed $P-\Pi$ is a projection. On the $51-a$ outside coordinates
  its $i$th column has entries of modulus at least $1/51$, since two
  ternary rows of length $r$ cannot be orthogonal.

We may multiply rows of $H$ by third roots in a local argument, with
the corresponding unitary conjugation of $T$. For any two such rows
$i,j$ there are $17+2\operatorname{Re}T_{ij}$ agreements in the full
matrix, by taking the real part of the inner product. This is at most
19 if all edges have weight one.

We will also use the frame bound in the following form. If the same
row vector $q$ has representations $u_j^*Y=q$ with pairwise disjoint
coefficient supports, then
$$
\|q\|^2\sum_j\|u_j\|^{-2}\le51.
$$
Indeed average the representations with weights proportional to
$\|u_j\|^{-2}$ and use $Y^*Y=51I$.

### Three coordinates

A relation on three coordinates can be scaled and dephased to
$(1,1,1)$ there. In fact the constant column gives coefficient sum
zero, so every other column on the triple is constant or has three
distinct entries. Some column must be nonconstant, since no two rows
of $Y$ are proportional. Solving with that column gives coefficients
proportional to the three roots.

After the dephasing, the columns on the triple fall into two classes,
proportional to $(1,\omega,\omega^2)$ or its conjugate, of sizes $a,b$.
Both are at most 16. A class of 17 would already exhaust the frame
bound $51$ in its direction. Every outside row would then be orthogonal
on those 17 positions to the common ternary pattern, which is impossible.
In particular a triple requires $v'\ge19$.

Distinct triples are disjoint. Two common coordinates would give two
independent relations on four coordinates, impossible since $4p<2$.
With a single common coordinate, its row of $Y$ would have inner
product of modulus at least $r/2$ with four other rows, by the two
classes above. Its squared inner products sum to $51r$, whereas
$r^2+4(r/2)^2>51r$.

### Four coordinates

A relation with four unit entries takes the form

$$x+y=z+w$$

on the corresponding rows of $Y$, after row phases. The signs of
the coefficients in $\pm\mu_3$ split two and two by reduction modulo
$1-\omega$. At each position either all entries coincide ($t$ positions),
or $x=z\ne y=w$ ($a$ positions), or $x=w\ne y=z$ ($b$ positions).
Three orthonormal coefficient vectors give the combinations

$$
(x+y+z+w)/2,\quad (x-y+z-w)/2,\quad (x-y-z+w)/2
$$

of squared norms $r+3t,3a,3b$ respectively. Each is at most 51.
If $a=17$ the second direction attains 51 and must be orthogonal
after applying the frame to the first. But their inner product is a
sum of 17 terms $\pm i\sqrt3$. Thus $a,b\le16$, so $t\ge r-32$ and
$r\le36$.

We will need the following disjointness property.

**Lemma.** When $v\le20$ and all edges have weight one, two distinct
supports of four-unit relations are disjoint unless $v\ge19$ and
there are three disjoint pairs with the same sum on $Y$. In that
case the two supports consist of two of those pairs each.

Indeed two relations meeting in at least three coordinates must be
proportional by the dimension bound on five coordinates. For overlap
one the projection on their span has diagonal $2/5$ there. For overlap
two with nonproportional restrictions, the diagonal on the overlap
is at least $5/13$. To see this, let $c$ be their inner product.
Inverting the two-by-two Gram gives diagonal $(8-|c|^2)/(16-|c|^2)$
at either shared coordinate, and $|c|^2\le3$. This exceeds $19/51$.
For $v=20$ with $v'\le19$ use $P_{ii}\le19/51$ directly.
For $v=v'=20$ the improved projection bound with $a=6$ gives
$20/51-45/51^2<5/13$, which covers the last possibility.

For proportional restrictions on a common pair, there are three
disjoint pairs with the same sum or the same difference, using
consistent row phases. Any vector represented by all three pairs
with coefficients of modulus one has squared norm at most
$51\cdot2/3=34$, by averaging the representations. A difference
would then have at most 11 nonzero positions, hence at least
$r-11\ge20$ agreements, impossible.

For the sum case, $r\ge33$ would give
$r+3t\ge r+3(r-32)\ge36$. This proves the lemma.

## 2. Supports of size at most 18

There is no triple in this range, so every positive degree is at least
four. First handle $v\le15$. A degree-four column would have four
unit entries. The bound $r\le36$ just proved allows this only at $v=15$.
There each of the pairs $xz,xw,yz,yw$ agrees at least $r-16\ge20$
times. All four edges would be nonunits and all four vertices would
have degree at least 11, exceeding the degree budget of 76. Thus
the minimum degree is five.

A nonunit edge would require
$5(v-2)+2\lceil153/v\rceil\le76$, possible only for $v=11,12$.
In these cases there can be just two nonunit endpoints, with one
edge of weight three between them. At $v=11$ even all other edges
would give an endpoint degree of at most 12 instead of the required
14. At $v=12$ both endpoints must meet every other vertex.

We recall two simple rank facts for a zero-diagonal Hermitian matrix
on active vertices.

1. At rank two or three the support is complete multipartite, with
   proportional rows within each part. Indeed up to sign the matrix
   is a Gram matrix of nonzero isotropic vectors for a form of
   signature $(1,k)$, $k=1,2$. Normalize the positive coordinate
   to one. Equality in Cauchy–Schwarz shows that orthogonality means
   proportionality. For rank two with unit edges there are just two
   parts, since a unit triangle has determinant $2\operatorname{Re}u\ne0$
   for a unit $u\in\pm\mu_3$.
2. At rank at most four, a unit triangle must dominate the support.
   Its three directions span a nondegenerate space. The complement
   has dimension at most one and contains no nonzero isotropic vector.

At 12 the rank is at most two, so in the nonunit case the two
universal vertices form singleton parts. Each other vertex has degree
five, corresponding to a part of size seven. The remaining ten cannot
partition that way. With unit edges, at 11 or 12 we have a complete
bipartite support of rank two. For parts of sizes $a,b$ the nonzero
spectral factor of $\det(17I+T)$ is $17^2-ab$, prime to 17, leaving
an odd valuation from the nullity. At 13 or 14 the rank is at most
three. Each part has size at most $v-5$, requiring at least $5(v-5)>38$
edges by concentrating the part sizes as much as possible.

At 15, rank at most four and degree sum at most 76 exclude triangles.
Indeed a triangle has at most ten edges going to the twelve remaining
vertices. At a vertex of degree five, the coefficients split four to
one in sign modulo $1-\omega$. After phases its relation reads
$x_1+x_2+x_3+x_4=x_5$ on $Y$. At every position exactly two summands
equal $x_5$. But all four pairs with $x_5$ are orthogonal on the
full rows by triangle-freeness, giving $2r\le4\cdot17$, impossible.

### The four-coordinate test at 16, 17 and 18

There is a degree-four column in this range. Let $D$ be its support,
dephased as $x+y=z+w$, and let $f=(1,1,-1,-1)$ there. At 17 and 18
there are no nonunits by $4(v-2)+2\lceil153/v\rceil>76$.
At 16 a nonunit requires two degrees ten with all other degrees four.
But the four cross pairs $xz,xw,yz,yw$ agree at least 19 times,
so all are edges. At least two vertices of $D$ would have degree
four. A degree-four column indexed by a vertex of $D$ would give an
intersecting four-unit support distinct from $D$. This is impossible
even before assuming unit edges at $v=16$. In the lemma the only use
of that assumption was for a common difference. Here each difference
across the signs has squared norm at least $3(r-16-t)\ge42$ since
$t\le5$, already above 34.

Call a column exceptional for $D$ if its restriction to $D$ is not
a multiple of $f$. If any exist then at least four do. Indeed
$T$ maps $f^\perp$ on $D$ into the relations supported on the
exceptional indices, and this map is nonzero. We give the short
degree test for these columns. Write $d$ for the degree of one
and $k$ for its number of entries on $D$.

* At 16 and 17 all four cross edges on $D$ are present, so all four
  columns indexed by $D$ are exceptional, with $k=2$ or 3.
  We claim $d\ge8$ at 16 and $d\ge6$ at 17 for these columns.
* At 18 at least four exceptions would exhaust the degree budget,
  so all four would have degree five. We claim each then has $k=2$.

Here are details of the test. At 18, $k=1$ gives projection diagonal
$7/19>18/51$ on the shared coordinate and $k=4$ violates the dimension
bound on five coordinates. For $k=2,3$, first suppose the restrictions
are proportional on their intersection. For $k=2$ the corresponding
pair combination has squared norm at least 44 at 16 and 40 at 17.
Indeed a sum has norm squared $r+3t$ and a difference has at least
$r-19$ nonzero positions. The pair combination is represented by two
disjoint pairs and by $d-2$ outside entries. Averaging with weights
inverse to the squared coefficient norms gives
$44(1+1/(d-2))\le51$ or $40(1+1/(d-2))\le51$, respectively.
For $k=3$ the combination equals a single row up to sign. Its minimal
squared coefficient norm on $D$ is at most $3/4$ by subtracting the
$f$ direction. Thus $r(4/3+1/(d-3))\le51$.

For nonproportional restrictions, $k=2$ cannot violate either claimed
lower bound at 16 and 17. Indeed the two cross entries
must both be $1$ at 16. At 17 each is in $\{1,-\omega,-\omega^2\}$.
For $d\le5$ the projection diagonal is at least
$(4+d-3)/(4d-3)\ge6/17>17/51$.
For $k=3$, let $N$ be the squared norm of the sum of the three
relative unit phases. Either $N=7$ (two equal and the third at
$60^\circ$) or $N\le4$. Inverting the Gram on the two columns
gives some projection diagonal at least $d/(4d-7)$ in the first
case, using the exceptional phase, or at least
$(4+d-2N/3)/(4d-N)$ in the second, by averaging. These exclude
$d\le7$ at 16 and $d\le5$ at 17 and 18. This proves the claims.

At 16 the four internal degrees alone now exceed the available excess
of 12 over degree four. At 17 they exhaust the excess of eight,
so every outside column restricts to a multiple of $f$. Then
$T[D,D]$ maps $f^\perp$ into the line of $f$, by the dimension bound
on four coordinates. Such a Hermitian matrix is $fu^*+uf^*$ for
some $u$. Zero diagonal makes each $u_i/f_i$ purely imaginary, so
no nonzero off-diagonal entry can be a unit. This is a contradiction.

At 18 suppose there are four exceptions, indexed by $E$. The map
from $f^\perp$ has rank one by the dimension bound on $E$. Thus
the four restrictions of exceptional columns, projected off $f$,
are proportional. Each restriction has two unit entries. If the
two-element supports are equal the proportionality factor is a ratio
of units. If different, they must be complementary (otherwise a common
zero prevents a multiple of $f$ in the comparison). In this case both
restrictions are multiples of $f$ on their respective supports, again
giving a unit ratio. Consequently the image is generated by a four-unit
relation on $E$. By the lemma $E$ is disjoint from $D$ or equal to
it, the latter impossible by the preceding purely imaginary argument.

All vertices outside $E$ now have degree four. Any such vertex whose
neighbourhood meets $E$ sees exactly $E$ by the lemma. The other
vertices lie in detached complete bipartite components with parts of
size four. Indeed each neighbour is also of degree four, and their
four neighbourhoods sharing the original vertex must coincide.
Thus $18-4-\ell$ is divisible by eight for some $0\le\ell\le5$,
counting the outside vertices with neighbourhood $E$. This is impossible.

We are left at 18 with no exceptions for any degree-four support.
Vertices in each such support have proportional rows of $T$, hence
equal degrees. A degree above four would therefore use all four units
of excess, giving a set $E$ of four degree-five vertices that is itself
a four-unit support. The same count again fails. With all these
supports of degree four, each pairs with another in a detached
four-by-four bipartite component. Any other vertex would have no
degree-four neighbour, impossible with at most four high vertices.
This finishes the range through 18.

## 3. Rigidity of triples for $19\le v\le25$

We show that every relation on a triple $D$ forces the three
corresponding rows of $T$ to be proportional. Dephase its vector to
ones on $D$. The issue is whether a column $z$ of $T$ can be
nonconstant on $D$. Call such columns exceptional and denote their
index set by $E$. As before, $T$ maps the plane of zero sums on $D$
to relations supported on $E$, so a nonempty $E$ has size at least
three.

Write $d=\|z\|^2$, $k=\|z_D\|^2$. Let $u,w$ be the squared moduli
of the two nonconstant Fourier coefficients of $z_D$, taken without
normalization. They are Eisenstein norms, not both zero. With the
two class sizes $a,b$ of the triple we have

$$
d\ \ge\ k+uF(a)+wF(b),\qquad F(a)=\frac{a}{51-3a}. \tag{1}
$$

In fact, sum the $a$ columns of $Y$ with appropriate phases and
divide by $\sqrt a$, and do the same for $b$. These vectors are
orthogonal and remain orthogonal off $D$, where their squared norms
are $51-3a,51-3b$. Since $z^*Y=0$, the two outside inner products
have squared moduli $au,bw$. Bessel's inequality gives (1).

If one mode vanishes, $k\ge2$ and the other mode has squared
modulus at least three by reduction modulo $1-\omega$. Thus in
this case $d\ge2+3F(35-v)$, since $a,b\le16$. Otherwise
$d\ge1+F(\lfloor(51-v)/2\rfloor)+F(\lceil(51-v)/2\rceil)$ by convexity.
The resulting integer bounds are small.

| $v$ | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|
| minimum $d$, both modes present | 12 | 9 | 6 | 6 | 5 | 4 | 4 |
| minimum $d$, one mode zero | 18 | 10 | 7 | 6 | 5 | 4 | 4 |
| total available excess $76-3v$ | 19 | 16 | 13 | 10 | 7 | 4 | 1 |

Suppose $E$ is nonempty. This is possible only at $21\le v\le24$,
with three or four members. Four are possible only at 21 or 24.
A degree-six exception at 21 has $k=1$ by (1).
A degree-four exception at 24 also has $k=1$. Otherwise (1) forces
$k=2$ with just one mode present. On at least 11 columns of $Y$ the
two terms on $D$ then sum to a fixed multiple of the common column
phase with modulus $\sqrt3$. The two outside unit terms must cancel
that sum. Two units summing to a number of modulus $\sqrt3$ are
determined as an unordered pair and have opposite signs in
$\pm\mu_3$. Their signs are fixed by their coefficients, so both
outside rows are proportional on those positions to the common
phase. Five rows proportional on 11 columns contradict the frame
bound $5\cdot11\le51$.

**The exceptional set is disjoint from $D$.** The map from the
zero-sum plane has rank one, by the dimension bound on $E$.
If some index of $D$ is not exceptional, that column vanishes on $D$
by its zero diagonal, so the corresponding row vanishes there as
well. The restriction of the zero-sum plane to the remaining
coordinates is onto, hence $T[D,D]$ has rank at most one and is zero.
If $D\subseteq E$, the image of the plane must lie on the original
triple line by the dimension bound on $E$. As in Section 2 every
off-diagonal entry on $D$ is then purely imaginary. All three vertices
would be incident to nonunit edges, exceeding the excess bound since
$3(\lceil153/v\rceil-3)>76-3v$ for $21\le v\le24$.

If $|E|=4$, at least three exceptions have $k=1$, using the table
and the preceding degree tests. All three touch the same vertex
$x\in D$, since the projections of their restrictions onto the
zero-sum plane must be proportional. The other two vertices of $D$
have at least two neighbours outside $E$ by the minimum support
size. Every such neighbour also sees $x$. Thus $x$ has degree at
least five, spending at least two units of excess when at most one
is available after the four exceptions.

If $|E|=3$ the image gives a triple on $E$. No exceptions for this
new triple are possible. They would be disjoint from $E$ and would
cost at least another three times the minimum excess in the table.
Thus the three columns indexed by $E$ are proportional and have equal
degree. In (1) they have $k\le2$, since $k\ge3$ would raise both
bounds past $\lfloor(76-3v)/3\rfloor+3$. Hence some member of $D$
misses $E$ and has at least three ordinary neighbours common to all
of $D$. The edges from $E$ to $D$ therefore spend at least three more
units of excess on $D$.

Only $v=21$ remains. All of $E$ have degree six and see one vertex
$x\in D$. There are exactly three common neighbours $A$ of $D$
outside $E$, and $x$ has degree six. At most one unit of excess
remains. The members of $A$ see just $D$, since subtracting the
triple direction from any of their columns leaves at most one entry.
The same argument applies to the five neighbours of $E$ other than
$x$. These sets together with $D,E$ form a component of order 14.
Among the seven remaining vertices there is at most one of degree
above three. The neighbourhood of any degree-three vertex is a
triple with no possible exception in that component. Its vertices
have equal degree, necessarily three, giving a detached
three-by-three bipartite component. This cannot leave one active
vertex. We have proved the rigidity claim.

## 4. Separating the remaining vertices

Take **all** the triples of relations. They are disjoint, with
proportional rows of $T$ on each triple and no internal edges. We
call them blocks. Edges incident to a block have weight one. Indeed
a nonunit edge would make its three vertices and an outside endpoint
each have degree at least $\lceil153/v\rceil$, exceeding the excess
budget for all $19\le v\le25$.

Let $R$ be the principal matrix outside the blocks, with zero rows
and corresponding columns removed, and write $h$ for its order.
Each column of $R$ extended by zeros is a relation, since we have
subtracted multiples of block vectors. Consequently each has at
least four entries and $\operatorname{rank} R\le ph$. Put

$$
\sigma=\sum_D(d_D-3),\qquad
\tau=\sum_{x\notin\cup D}\big(k_x-\mathbf1_{x\notin R}\big),
$$

where $x$ ranges over active vertices only, $d_D$ is the common
degree in a block, $k_x$ counts adjacent blocks, and the indicator
refers to vertices outside the $h$ retained ones.
Let $L=2U(R)-4h$ be the excess degree inside $R$,
where $U(R)$ sums upper-triangular edge weights. Then

$$
h+L+3(\sigma+\tau)\le76-3v,\qquad
v-h\equiv\sigma-\tau\pmod6. \tag{2}
$$

The inequality simply adds degrees. For the congruence, if there
are $b$ blocks and $e$ adjacent pairs of blocks, then
$3b+\sigma=6e+\sum k_x$, giving $v-h=6(b-e)+\sigma-\tau$.
A block of degree three has another whole block as neighbourhood.
Thus $\tau>0$ needs $\sigma\ge1$, and needs $\sigma\ge2$ if $h=0$.
Also either $v=h$ or $v-h\ge6$. With fewer than six vertices
outside $R$ a single block would need at least two neighbours in
$R$, giving $h+3(\sigma+\tau)\ge v-5+9>76-3v$.

Here are the bounds from (2) for $h>0$, using $h\ge5$ and $ph\ge2$.
Entries in the right column give $h$ with the corresponding upper
bound for $L$ in parentheses. They can be obtained by taking
$0\le\sigma+\tau\le\lfloor(76-3v-h)/3\rfloor$ and keeping the
smallest sum giving the required difference modulo six.

| $v$ | $h$ (maximum $L$) |
|---|---|
| 19 | 6 (10), 7 (12), 8 (2), 10 (0), 11 (2), 12 (4), 13 (6), 19 (0) |
| 20 | 6 (4), 7 (6), 8 (8), 13 (0), 14 (2) |
| 21 | 7 (0), 8 (2), 9 (4) |
| 22 | 10 (0) |
| 23 | 5 (2) |

**All edges of $R$ are units.** A nonunit of weight $w$ requires
$L\ge2(\lceil51w/v\rceil-4)$ by applying the coordinate bound to
the columns of $R$. The table leaves only $w=3$ at $v=19,h=6,7$
or $v=20,h=8$, with only two possible nonunit endpoints. At 19
even meeting all other vertices gives degree at most $h+1<9$.
At 20 both endpoints must have weighted degree eight and support
degree six, while all others have degree four. The rank is at most
three. In a complete multipartite graph on eight vertices this would
require two vertices in parts of size two and six in parts of size
four, impossible.

### Low ranks

For rank at most three use the complete multipartite description of
Section 2. At $h\le7$ the rank bound is at most two, too small for
minimum degree four. At $h=8,9,10$ with rank at most three we have
at most 20 edges. Three or more parts require at least
$4(h-4)+3$ edges since every part has size at most $h-4$. The only
possibilities are $4,3,1$ or $4,2,2$ at $h=8$ (four parts require
at least 21 edges). Here rank three and proportionality within parts
put a nonzero direction supported on the smallest part in the image,
impossible.
Hence the only outcomes are complete bipartite matrices of rank two
on parts $4,4$ or $4,5$, using 16 or 20 edges.

At $h=10$ with rank four, $R$ is four-regular. A triangle cannot
dominate the seven remaining vertices, so none exists. A shortest
odd cycle would have length at least five and be induced. Its
determinant is twice the real part of a unit, impossible by rank.
Thus the graph is bipartite with equal parts of size five. Its
off-diagonal matrix $B$ has rank two and one zero in every row and
column. After permutations $B\circ\overline B=J-I$ has rank five,
whereas expanding $B$ as two rank-one terms bounds the product rank
by four.

### Larger residual matrices

For $h\ge11$ the table gives $v=19,L\le6$ or $v=20,L\le2$. We call
vertices of degree four within $R$ low and the others high. The
neighbourhoods of low vertices are four-unit supports. We treat
overlap by a compression which also explains why six coordinates
can behave differently from four.

Suppose two distinct such supports meet. By Section 1, after phases
the corresponding six vertices form three pairs with a common sum
on $Y$. Write $W$ for the two-dimensional space of vectors constant
within pairs with the three constants summing to zero, extended by
zeros. It consists of relations and its projection diagonal on
these six coordinates is $1/3$.

**Every column of $R$ restricts to $W$ on these six coordinates.**
First consider a column $z$ of degree $d\le6$ at 19, or $d\le4$ at 20.
If two entries in a pair differ, subtract the projection on $W$.
Some residual coordinate has modulus at least $1/2$ by the
Eisenstein lattice. The span of $W,z$ then uses at least
$1/3+1/(4d)>p$ at that coordinate. Thus the entries are constant
on each pair. If their three constants have nonzero sum, its
modulus is at least one. The common pair sum on $Y$, of squared
norm at least $r$, is now represented on the outside coordinates
with squared coefficient norm at most $d-2$. Combining this with
the three pair representations gives $r(3/2+1/(d-2))\le51$,
impossible in the stated ranges. Finally a failure of the assertion
for any column gives a nonzero relation supported on the failing
indices, by applying $R$ to a vector on the six vertices perpendicular
to $W$. At least three failures are needed. They cost at least nine
units of excess at 19 or three at 20, both impossible.

The six-by-six internal matrix is zero. After identifying each pair
its three-by-three matrix has zero diagonal and row sums zero, so
its entries are purely imaginary, impossible for units. Each outside
neighbour sees four or six of these vertices. Let $k$ count these
neighbours and $j$ count those seeing all six. Then
$4k+2j\ge24$ and $2j\le L$. Each column restricted to the remaining
$h-6$ vertices is still a relation by subtracting a vector of $W$.
A vertex seeing the six and also having an outside edge thus costs
at least four units of excess. There can be at most one such vertex.
For $h\le14$ we have $k\ge5$ from $4k+2j\ge24$ and $j\le3$.
This leaves at most three non-neighbours of the six, so no outside
edge is possible, since a nonempty outside graph needs at least
five active vertices. At $h=19$ regularity gives $k=6,j=0$, leaving
seven detached vertices. A four-regular graph on seven vertices
has intersecting distinct neighbourhoods (complete coincidence is
impossible by zero diagonal). Applying the same argument there
would require six further neighbours. This excludes $h=19$ here.

Consequently $R$ is bipartite with parts of sizes six and $k=h-6$.
The edge count $24\le4k+2j\le 2h+L/2$ leaves only $k=6,j\le1$
or $k=7,j=0$. Its rectangular block $B$ has rank two since its
rows span $W$ on the six coordinates. The product of the two nonzero
eigenvalues of $BB^*$ is $12c$, where $c$ counts unordered pairs
of nonproportional rows of $B$. Indeed on the three pairs each row
is a unit multiple of a difference of coordinate vectors or has
three unit entries summing to zero. At most one is of the latter
type. For two nonproportional rows every minor using distinct
coordinate pairs has modulus one, by the zero sums. There are
$3\cdot2^2$ such minors. Sum their squared moduli by Cauchy–Binet.
For $k=6$ we have $c\le15$, and for $k=7$ there are only three
directions, giving $c\le16$ by balancing their multiplicities.
In particular $0<c<17$.

It remains to check the case of **disjoint or identical**
low neighbourhoods. Each neighbourhood containing a low vertex
pairs with another neighbourhood. Indeed if low vertices $i,j$ are
adjacent, every low member of $N(i)$ sees exactly $N(j)$ since its
neighbourhood contains $i$, and conversely. If all vertices are low
this gives only detached four-by-four components, impossible for
the orders in the table with $h\ge11,L=0$. More generally such a
pair occupies eight vertices, so for $h\le14$ there is at most one.

There are at most six high vertices. Without a paired set, every
low vertex sees the same four high vertices. There are at least
seven low vertices by the table, so this costs at least twelve units
of excess. With a paired set, if the remaining $h-8$ vertices are
all high, they can only see high vertices, requiring at least six
high vertices overall. The table forces $h=13$ and six vertices of
degree five. Each of the
five high vertices outside the paired set must see all five other
high vertices. This fills the degree of the unique high vertex inside
the paired set, which must also see four low vertices, impossible.

Otherwise a remaining low vertex requires a further neighbourhood
of four high vertices. Again $h=13$ by the table, and the paired set
contains at most two high vertices. If just one, its degree is at
most six and subtracting the opposite neighbourhood leaves at most
two entries. If two, each has degree five and sees at least three
low vertices on the opposite side. Subtracting the opposite
neighbourhood cancels those three or four entries and leaves a
nonzero relation supported on at most three coordinates. This too
is impossible, since all triples were removed from $R$. Hence the
paired set is detached, leaving five vertices including four high
ones, impossible by degree. This finishes the disjoint case.

## 5. Compression and the norm obstruction

For a bipartite component with rectangular block $B$, its contribution
to $\det(17I+T)$ apart from nullity is
$\prod_{\lambda\ne0}(17^2-\lambda)$ over the nonzero eigenvalues of
$BB^*$. Thus if all components are bipartite and their respective
products of nonzero eigenvalues are prime to 17, the valuation is the
total nullity, odd because all ranks are even. Section 4 already
proves the required condition for a detached $R$. For parts $4,4$
or $4,5$ the products are 16 or 20. For the two larger possibilities
they are $12c$ with $0<c<17$.

For clarity (2) now leaves the following parameters. The two
larger possibilities use $L=0$ or 4 at $h=12$ and $L=4$ at $h=13$.
The case $h=9$ also requires $L=4$.

| $h$ | possible $(\sigma,\tau)$ |
|---:|---|
| 0 | $(0,0),(1,0),(2,0),(3,0),(2,1),(3,1),(3,2)$ |
| 8 | $(0,0),(1,0),(1,1),(1,2)$ |
| 9, 13 | $(0,0)$ |
| 12 | $(1,0)$ |

In all rows with $\tau>0$, (2) forces $v\le20$, so the four-coordinate
lemma of Section 1 applies.

There is no block meeting both another block and vertices outside
the blocks. Removing the whole block contributions from its column
would leave a relation on at most $\sigma\le3$ coordinates outside
all triples. Hence components consisting only of adjacent blocks
are paired blocks or a star of two blocks facing a third, by the
same bound $\sigma\le3$. In either case the rectangular matrix
has rank one, with spectral product 9 or 18.

If $\tau=0$, all other blocks face disjoint sets of outside vertices
and $R$ is detached. These components have rank-one rectangular
matrices with spectral product $3d_D$, $4\le d_D\le6$. This suffices
for the contradiction at 17.

If $\tau>0$ and $h=8$, the unique degree-four block meets $\tau$
vertices of $R$, since no outside vertex can be shared between two
blocks. The two parts of $R$ are four-unit supports. Intersection
of size one is forbidden by Section 1, so $\tau=2$ with both vertices
in the same part. Combining the block and the opposite part on
one side of a bipartite component, compress the proportional rows
in groups of three and four. The two-row Gram matrix has diagonal
12 and 16 and off-diagonal entry $\sqrt{12}\,z$ with $|z|\le2$.
Its determinant $12(16-|z|^2)$ is prime to 17, as required.

Finally let $h=0,\tau>0$. At most three blocks have degree above
three. Two degree-four blocks cannot have just one common neighbour,
again by Section 1. Thus there is only one interacting pair, of
degrees $4,d$ with $d=4$ or 5. Indeed a vertex shared by three
degree-four blocks would consume all of $\tau$ and give pairwise
intersections of size one. Two distinct overlaps among three blocks
would also give such an intersection. Compressing the two interacting
blocks yields the row Gram matrix

$$3\begin{pmatrix}4&z\\\bar z&d\end{pmatrix},\qquad |z|\le2.$$

Its determinant is prime to 17 unless $d=5$ and $|z|^2=3$. This
last case needs two shared neighbours, hence
$(\sigma,\tau)=(3,2)$ and $v=19$ by (2) and $v\le25$.
The component has $6+4+5-2=13$ vertices, leaving one pair of
degree-three blocks. Their factor $17^2-9=280$ is divisible by
five exactly once. The interacting component has factor
$17^4-27\cdot17^2+153=75871$, prime to five. We obtain an odd
valuation at five instead, also impossible for an Eisenstein norm.
This proves the theorem.
