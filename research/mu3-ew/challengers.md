# Which pure supports can compete with the mixed determinant?

Let $H$ be a matrix over $\mu_3$ of order $n\equiv15\bmod18$ and put
$$
 B_*^2=(n-3)^{(n-1)/2}(n+3)^{(n-3)/2}(n^2+3).
$$
The comparison below does not assume that a weighing matrix exists.
Write $HH^*=nI+3T$, $H^*H=nI+3S$ and $Q=\tfrac12\|HH^*-nI\|_F^2$.
We assume the row and column colourings are pure, so $T,S$ have
Eisenstein integer entries, and **neither support has an isolate**.

**Theorem.** Put $Q_*=\tfrac{15}2(n-1)$. For all sufficiently
large such $n$ the following conditions are equivalent.
$$
 |\det H|^2\ge B_*^2
 \quad\Longleftrightarrow\quad
 Q\le Q_*
 \quad\Longleftrightarrow\quad
 Q\le Q_*-24.
$$
Whenever they hold, $|\det H|^2>B_*^2$ strictly. After permutations
and third-root scalings both $T$ and $S$ have the same components.

* pairs of sign $\epsilon$,
* triangles and hexagons of sign $-\epsilon$,

where $\epsilon\in\{1,-1\}$ is common to all components. Every
remaining edge phase is one. In particular this classification holds
up to the *determinant* of the mixed construction, beyond the energy
range $\|T\|_F^2\le3n/2$.

There are two possibilities.

1. There are no hexagons. Then $\epsilon=1$ and the pair and triangle
   counts are **exactly** $(n+3)/3,(n-6)/9$. This is precisely the
   factorization problem in the [inverse construction](triangle-factors.md).
   In particular for large $n$ it requires $n\equiv87\bmod108$.
2. There are at least $(n-6)/27$ hexagons.

If neither $n+6$ nor $n-6$ is an Eisenstein norm, no such pure matrix
can reach either benchmark. This occurs on infinite arithmetic progressions.
For example impose also $n+6\equiv5\bmod25$ and $n-6\equiv11\bmod121$.
The conclusion is a comparison with the numerical benchmark only.

The proof uses polynomial transforms of the two perturbations. A
transformed matrix that annihilates certain components has a severe
entrywise restriction because $H$ is flat. At degree three, a
second-order term of the determinant forces every such vertex
to lie in a triangle. The three relations from that
triangle can be tested simultaneously.

## 1. The critical window

Work along any sequence with $n\to\infty$ on which either
$Q\le Q_*$ or $|\det H|^2\ge B_*^2$. All estimates
are uniform over vertices, and one can pass to subsequences. Put
$$
 D=\|T\|_F^2=\|S\|_F^2=2Q/9,\qquad
 \Delta=D-5n/3,\qquad C=\operatorname{tr} T^3=\operatorname{tr} S^3.
$$
The equality of spectra and $TH=HS$ follow from the two Grams.
The energy hypothesis gives $\Delta\le-5/3$ directly. Under the
determinant hypothesis, as
$-\log(B_*^2/n^n)=15/(2n)-12/n^2+O(n^{-3})$, the eigenvalue deviations
of $HH^*/n$ from one tend uniformly to zero and the sum of their
squares is at most $(15+o(1))/n$. Indeed sum $x-\log(1+x)$ and use
its expansion at zero. Thus in both cases $D\le5n/3+o(n)$.

Let $d_i=(T^2)_{ii}$ and $d'_j=(S^2)_{jj}$ be the positive weighted
degrees. For $U=TH=HS$, each entry has modulus at most
$\min(d_i,d'_j)$ since nonzero Eisenstein integers have modulus at
least one. At a vertex of degree $d=d_i$ write $c_i=(T^3)_{ii}$.
Then
$$
 n(d-1)+3c_i=\sum_j(|U_{ij}|^2-1)\le(d+1)(D-n).
 \tag{1}
$$
Since $|c_i|\le d\sqrt D$, this gives
$d\le D/(2n-D-3\sqrt D)\le5+o(1)$, hence $d\le5$, on both sides.
Now $\|T\|_{\rm op}\le5$, so $H$ is invertible eventually,
$c_i=O(1)$ and under the determinant
hypothesis the log expansion gives
$$
 \Delta\le -8/3+2C/n+O(1/n).
 \tag{2}
$$
Indeed the negative log determinant ratio squared is
$9D/(2n^2)-9C/n^3+O(n^{-3})$. In particular $\Delta$ is bounded
above under either hypothesis. It is an odd integer since $D$ is even.

Each side has a unit leaf by the average degree. At two opposite
leaves the identity $TH=HS$ equates the edge moduli, so every leaf
edge is a unit. A nonunit edge at a vertex therefore requires
$d=4$ or $5$, and the row sum of moduli is at most
$d-3+\sqrt3$. More generally, if $|U_{ij}|\le L$ throughout a row,
the coefficient $d+1$ in (1) can be replaced by
$$
 \max_{z=2,3,4,5} \frac{\min(L^2,z^2)-1}{z-1}.
$$
For the nonunit bound this is less than $4$ at $d=4$ and less than
$5$ at $d=5$, impossible in (1). Thus every edge is a unit.

Reducing the intertwining equation modulo $1-\omega$ gives one
common residue $\epsilon=\pm1$ from a leaf. Call an edge positive
or negative according to its sign in $\epsilon T,\epsilon S$,
writing units in $\pm\mu_3$. At degrees $1,2,3$ the incident signs
are respectively $+$, $--$, $++-$. At degree four only $++++$ is
possible. The other pattern $+---$ gives $L^2\le13$ and coefficient
at most four in (1). At degree five only $-----$ is possible: the
other pattern $+++--$ has $L^2\le19$ and coefficient at most five.
Indeed opposite signs give real part of the cross product at most
$1/2$. At degree three we have $L^2\le7$.

We repeatedly use two elementary observations.

* For a fixed integer polynomial $p$, put $P=p(T)$ and $P'=p(S)$.
  Then
  $$
  HP'H^*=nP+3TP=nP+O(1)\quad\text{entrywise}. \tag{3}
  $$
  The bounded degrees give the last estimate. If $P'$ is supported
  on $m'$ vertices, the image of $P$ lies in the span of those
  $m'$ columns of $H$, by $PH=HP'$. Their Gram has eigenvalues in
  $[n-15,n+15]$, so the orthogonal projection onto $\operatorname{im}P$
  has diagonal at most $m'/(n-15)$.
* On columns from opposite pair components we have $T^2H_{*,j}=H_{*,j}$.
  If there are more than $n/3$ such columns, every component that
  is a cycle of degree-two vertices is a triangle or hexagon and
  can be dephased to have all negative edges in $\epsilon T$.
  Indeed lift the cycle of length $a$ to the infinite path, removing
  the phases along it. Each vector in $\ker(T^2-I)$ has period six
  there by the recurrences $x_{i-1}+x_{i+1}=\pm x_i$ for the two
  eigenspaces. Also $x_{i+a}=\eta x_i$ for a fixed third root $\eta$.
  If $a\nmid6$, two nonadjacent vertices must be proportional on
  all these columns by fixed phases. Use vertices six steps apart
  unless $a=5,7$, when coprimality makes all vertices proportional.
  This is impossible since nonadjacent ternary rows agree after any
  rephasing on exactly $n/3$ positions. Hence $a=3,6$ and the
  twist satisfies $\eta^{6/a}=1$, so $\eta=1$.

## 2. Degree five forces even order

At a degree-five vertex, (1) is tight up to $O(1)$, since
$4n+O(1)\le6(D-n)$. All but $O(1)$ opposite vertices have degree
one or five, as every other degree gives strict loss in (1).
The number of opposite degree-five vertices is $n/6+O(1)$. This
holds in reverse as well. In fact no other degrees occur. For
$d=2,3,4$ the right side of the equality in (1) would be at most
$(d^2-1)n/6+O(1)<n(d-1)+O(1)$ with a linear gap.

Thus the leaves are in pairs by their signs. Put $P=T^2-I$ and let
$\Pi$ project onto its image. On the degree-five vertices we have
$P_{ii}=4$, and $\Pi_{ii}\le1/6+O(1/n)$ by (3) and the opposite
count. Now $\Pi-P/24$ is positive semidefinite by the operator norm
bound on $T$. Its diagonal is $O(1/n)$ everywhere, so all entries
are $O(1/n)$. Multiplying by the bounded row sums of $P$ gives
$P^2-24P=O(1/n)$ entrywise, hence $P^2=24P$ by integrality.
Thus the number of degree-five vertices is $6\operatorname{rank}P$,
which makes $n$ even.

## 3. Degree four and the cubic polynomial

Suppose there is a vertex of degree four. Let $a,m,b$ count vertices
of degrees $4,3,2$ respectively and use primes on the opposite side. Equation
(1) gives
$$
 3n+O(1)\le 15a'+6m'+3b'=3(D-n)+6a',
$$
using the degree-three bound on that side. Thus $a'\ge n/6-O(1)$
and the same holds in reverse. No degree three is possible. Indeed
at such a vertex (1) would have right side at most
$3(D-n)-3a'\le2n-3a'+O(1)$. So the degrees are $1,2,4$.
Vertices of degree two form separate cycles by signs, and the
other components have degrees one and four.

**If a side has no pair, neither side has a pair.** Each side has
at least $n-D/2\ge n/6-O(1)$ tree components. Without pairs, some
tree must be a star with four leaves. Otherwise each tree supplies
at least two distinct degree-four neighbours of leaves, more than
the $2n/9+O(1)$ available. A star excludes a pair on the other
side because its square has eigenvalues zero and four whereas a
pair column is a full-support vector in $\ker(T^2-I)$.

Suppose there are no pairs. Take $P=T^3-4T$. Let $r$ count oriented
edges between degree-four vertices and $b$ count degree-two vertices.
The number of leaves is $4a-r$, so
$$
 3r+2b=5D-8n\le n/3+O(1).
$$
The sum of entry moduli of $P$ is at most $12r+4b$. Indeed paths
of length three without immediate reversal contribute at most nine
per oriented central edge between degree-four vertices, and one
per oriented cycle edge. Paths with immediate reversal, after the
subtraction of $4T$, give coefficient $d_i+d_j-5$ on edge $ij$.
This is three on internal edges, zero on leaf edges and minus one
on cycle edges.

Thus the sum of moduli on either side is at most $4n/3+O(1)$.
By (3) all nonzero entries of $P,P'$ must be units since
$\sqrt3>4/3$. On every internal oriented edge we can now save
at least four from the preceding count: coefficient three requires
at least two additional paths to reach modulus at most one, and
the resulting modulus is at most one. The new bound is
$8r+4b\le8n/9+O(1)$. Applying (3) again forces $P=P'=0$.

Consequently the spectra lie in $\{0,2,-2\}$ and the common rank
is even by trace zero. The product of the nonzero eigenvalues is a
signed power of two. On each side this product is the sum of the
principal minors of full rank. Choose an odd prime congruent to two
modulo three of odd valuation in $n$, which exists since $n$ is odd
and $n/3\equiv2\bmod3$. Each side admits such a minor prime to it,
contradicting the [principal-minor identity](kernel.md).

**Now suppose both sides have pairs.** Every tree component is a
pair. Otherwise a neighbour of an endpoint of a longest path has
at least three leaves. On a column from an opposite pair their
entries, rephased by the incident edges, must agree by $T^2H_{*,j}
=H_{*,j}$. But at the common neighbour $|(TH)_{ij}|=1$ by the
opposite pair and cannot be the modulus of three equal units plus
a fourth. Hence the number of vertices in pairs on each side is
at least $2n-D\ge n/3-O(1)$.

No two leaves share a neighbour. Otherwise their two rows of
$TH$ are proportional, so their rows in $H$ are proportional by
the same third-root phase on all opposite neighbours of leaves
by $TH=HS$. This gives at most $n/3$ such neighbours. The pair
vertices already account for $n/3-O(1)$ or more. So there are
only $O(1)$ opposite leaves outside pairs. But the opposite side
has at least $2n/3-O(1)$ leaves by $3a'+b'\le2n/3+O(1)$ and
$a'\ge n/6-O(1)$, impossible.

Write $\ell,\ell'$ for the counts of leaves outside pairs. Then
$\ell\le a$, $\ell'\le a'$. Each side has at least $n/2-O(1)$
vertices in pairs. In particular the cycle observation in §1
applies.

If $b=b'=0$, no leaf outside a pair is possible. Suppose such a
leaf is attached to $i$. Let $w$ be the sum of the other three
neighbour rows of $H$ with their incident coefficients in $T$.
Its squared norm is $3n+O(1)$. On opposite pair columns it
vanishes by $T^2H_{*,j}=H_{*,j}$ at the leaf. On all other
opposite leaves its squared modulus is at most three, since it
is a difference of two units in the same signed set of roots.
Thus
$$
 3n+O(1)\le9a'+3\ell'\le12a'\le8n/3+O(1),
$$
impossible. This works in reverse as well.

If either side has degree two, then both have
$a=b=n/6+O(1)$, $a'=b'=n/6+O(1)$. Indeed a degree-two row
requires $a'+b'\ge n/3-O(1)$ by (1), forcing both counts by the
previous inequalities, and now one can reverse the argument.
In this case $\ell,\ell'=O(1)$. To see it, let $z$ be a unit
vector constant on the three vertices of a normalized triangle,
or on one parity class of a hexagon, and zero elsewhere. Then
$Tz$ is up to sign twice another vector of this type. At every
degree-two row the two neighbour entries in $H$ agree on all
but $O(1)$ opposite columns of degree two or four. Indeed each
agreement contributes three to (1) and the sum is $n+O(1)$.
Thus the three rows on $z$ agree on all but $O(1)$ such columns.
So $H^*z$ has squared modulus three there, except at $O(1)$
positions. Its total squared norm is $n+O(1)$, leaving only
$O(1)$ squared mass on all leaves. The same holds for
$H^*Tz=SH^*z$. Each leaf outside a pair takes in the latter
vector the value of $H^*z$ at its degree-four neighbour up to
phase. This proves $\ell'=O(1)$, and similarly $\ell=O(1)$.

In either case we now compare the rows of $P=T^2-I$ at two
neighbours of a common degree-four vertex. Rephase the two rows
to make the incident phases agree. In that degree-four row of
$TH$, each opposite degree-four position where the two entries
of $H$ differ loses at least nine from the squared maximum 16,
since three equal roots and a fourth distinct give squared
modulus seven. If $b=b'=0$, there are at most
$$
 (15a'-3n)/9+O(1)\le n/27+O(1)
$$
such disagreements by (1). If degree two occurs there are only
$O(1)$ since $15a'+3b'=3n+O(1)$.

Subtract the two rows in (3). In the first case the opposite
$P'=S^2-I$ is supported on degree-four vertices and has absolute
row sums at most $15$. In the second case the degree-four rows
and the $O(1)$ leaves outside pairs contribute $O(1)$ in the
subtraction. The degree-two vertices have absolute row sums at
most three and number $n/6+O(1)$. The resulting upper bounds on
each entry of $n$ times the row difference of $P$ are respectively
$$
 (15\sqrt3/27)n+O(1),\qquad (\sqrt3/2)n+O(1).
$$
Both coefficients are below one, so the two rows of $P$ agree.
Undoing the phases, rows of $P$ at the ends of any even walk in
the degree-four components are proportional by third roots.
There cannot be a leaf in these components, as its zero diagonal
would force zero diagonal also at a degree-four vertex by Hermitian
symmetry.

Within each even-walk class the restriction of $P$ now has rank
one and diagonal three. Its support is confined to this class.
The class size is at most five since $P\preceq15 I$. It is at
least four since it contains all four neighbours of a vertex.
Yet each row must annihilate a column in an opposite pair, which
requires that size to be divisible by three. This contradiction
finishes the degree-four case.

## 4. Degree three and a projection on a triangle

We may now assume the only degrees are $1,2,3$. Let $m,b$ count
vertices of degrees three and two, and use primes on the other side.
If $m>0$, each such vertex satisfies $2n+3c_i\le3(D-n)$ by
(1) with $L^2=7$. Thus $c_i\le\Delta$. On either side
$$
 C\le m\Delta+2b,\qquad b=2n/3+\Delta-2m.
$$
This also holds if there are no vertices of degree three. Assume
some degree-three vertex occurs, orienting to have $m>0$. Then
$\Delta=O(1)$ in both directions. Under the determinant hypothesis,
substitution in (2) gives
$$
 (1-2m/n)\Delta\le -8m/n+O(1/n).
$$
As $m\le n/3+O(1)$ and $\Delta$ is odd,
$\Delta\le-1$. Under the energy hypothesis we already have
$\Delta\le-3$. Every degree-three vertex lies on a triangle.
Also $c_i\ge-6$, so only $\Delta=-5,-3,-1$ are possible.

**At least two triangles at each degree-three vertex.** This holds
for $\Delta\le-3$. Two triangles at a vertex must share an edge.
Their two other ends cannot both have degree two, since the common
vertex has just one negative incident edge. An end of degree three
must itself lie in two triangles, forcing the two ends adjacent
since both endpoints of the shared edge already have full degree.
Thus all degree-three vertices are in detached $K_4$ components.
All leaves are paired. Their number $n-b-m=n/3+m-\Delta$ on
each side is more than $n/3$, so the degree-two cycles normalize
as in §1.

On a $K_4$ the negative edges in $\epsilon T$ form a matching.
Conjugating by diagonal signs for the spectral calculation alone makes the
edge signs of $T$ uniformly $-\epsilon$. For $\epsilon=-1$ each
triangle in $T$ contributes at least $-1$ to the local $c_i$.
Thus $c_i=-3$ on the component. Its characteristic polynomial
is $x^4-6x^2+4x+\det T_{\rm comp}$. Modulo $1-\omega$ the matrix
is $J_4-I_4$, so $+1$ is not an eigenvalue. At $-1$ the polynomial
would require determinant nine, forcing equal singular values by
AM–GM, contrary to $c_i=-3$. This contradicts the existence of
an opposite pair column.

For $\epsilon=1$, at most one face at each vertex of the $K_4$
has nontrivial third-root phase product after removing the signs:
the contributions are $-2$ and $+1$. At most one face in all can
then have nontrivial product, and the oriented products multiply
to one, so none do. The component is equivalent for the spectral
calculation to $I_4-J_4$. The $-3$ eigenspace on either side consists of one
line per such component, with orthonormal basis vectors of support
four and entries of modulus $1/2$ there. In these bases $H$ has
entries of modulus at most four and squared row norms $n-9$.
Hence $n-9\le4m$, giving $b\le n/6+O(1)$.
As $n$ is odd, $b>0$. On either side the space for eigenvalues
$\pm2$ consists of the constants on the degree-two triples, taking
one triple per triangle and two parity triples per hexagon.
It has dimension $b/3$ and is transported by $H$. In normalized
triple indicators the entries have modulus at most three, whereas
each squared row norm is at least $n-6$. Thus $n-6\le3b$, impossible.

**The last unit of slack.** Now $\Delta=-1$, so we have the determinant
hypothesis. Equation (2) forces
$C\ge5n/6-O(1)$. Thus $m,m'\le n/10+O(1)$ and
$b,b'\ge7n/15-O(1)$ by the bounds above.

Each degree-three vertex gives a three-unit relation on the columns
of $H$ of degree two, with at most $O(1)$ exceptional positions.
Indeed on such columns $|(TH)_{ij}|^2=4$ except at $O(1)$ places,
since the total slack in $2n+3c_i\le3(D-n)$ is bounded. Write
its three summands up to a common sign as $x+y-z$ with
$x,y,z\in\mu_3$. The squared modulus is four only when they
are all distinct, giving the relation $x+y+z=0$ on its three
neighbours.

For any collection of at most four such relations, discard the
bounded number of exceptions from the opposite degree-two columns.
The remaining column Gram is $nI+O_{\rm op}(1)$. The projection
onto the orthogonal complement of the remaining columns therefore
has diagonal at most
$$
 p=1-b'/n+O(1/n)=1/3+2m'/n+O(1/n)\le8/15+O(1/n).
 \tag{4}
$$
It contains the adjoints of the chosen relations.

Two distinct triple supports cannot meet twice. If their restrictions
to the common pair are proportional, subtraction gives two rows
proportional on $b'-O(1)>n/3+2$ positions, impossible. Otherwise
the absolute inner product of the relations is one. The projection
onto their span has diagonal $5/8$ at a common coordinate, by
inversion of the two-by-two Gram, contradicting (4).
Consequently every degree-three vertex lies on just one triangle,
since two triangles sharing an edge give distinct neighbourhoods
at its endpoints with at least two common vertices.

Each triangle meeting a degree-three vertex has either three
such vertices (type A) or two and a degree-two vertex (type B),
by the sign rule. Two of its degree-three vertices give relations
meeting in one coordinate. The projection diagonal there is $1/2$,
so $m'\ge n/12-O(1)$. Applying the same reasoning in reverse gives
the bound for $m$ as well.

If there were only type B triangles meeting degree three, their
$m/2$ degree-two vertices would also have $c_i\le-1$ by the same
triangle. This deducts $3m/2$ from the upper bound $-m+2b$ on $C$,
giving $C\le4n/3-13m/2+O(1)<5n/6-O(1)$. Thus there are type A
triangles on both sides.

Take the three relations at one such triangle. Their three outside
neighbours are distinct, by the two-coordinate exclusion. In suitable
phases the matrix of the three relation columns on these six
coordinates is $\binom{N}{I_3}$, where $N$ has zero diagonal and
off-diagonal entries in $\mu_3$. The projection on their span
has compression
$$
 I_3-(I_3+NN^*)^{-1}
$$
on the interior coordinates. The matrix $I_3+NN^*$ has diagonal
three and unit off-diagonal entries, so its determinant is 17 or
20. Hence the three indicated projection diagonals are
$1-8/17=9/17$ or $1-8/20=3/5$. In particular
$m,m'\ge5n/51-O(1)$ by (4) in both orientations.

No outside neighbour of a type A triangle can have degree three.
Indeed its own triple would meet the six coordinates only at the
corresponding interior vertex. Meeting the other interior vertices
would create another triangle, and meeting another outside neighbour
would give two shared coordinates with one of the first triples.
Projecting out the first three relations, its new squared coordinate
at that interior vertex is at least $(8/20)^2$, and its squared
norm is at most three. Thus the projection diagonal increases by
at least $(8/20)^2/3$, contradicting (4).

Every type A triangle has at least one outside neighbour of degree
two: the negative internal edges form at most a matching, so some
vertex needs a negative edge outside. That neighbour is in no
triangle. If there are $a_0,b_0$ triangles of types A and B, this
gives at least $a_0/2$ degree-two vertices with $c_i=0$ in addition
to the $b_0$ with $c_i\le-1$. Therefore
$$
 C\le4n/3-5m-a_0-3b_0+O(1)
 \le4n/3-16m/3+O(1),
$$
using $m=3a_0+2b_0$. As $m\ge5n/51-O(1)$ this contradicts
$C\ge5n/6-O(1)$, finishing degree three.

## 5. The remaining spectra and the comparison

There are only pairs and degree-two cycles. As $C\le2b$ and
$b=2n/3+\Delta$, (2) implies $\Delta\le-1$ by oddness under
the determinant hypothesis. The energy hypothesis is stronger here.
There are $n-b=n/3-\Delta>n/3$ pair vertices, so all cycles
normalize to triangles and hexagons by §1. Write $k,t,h$ for
their counts and put $q=t+2h$. They agree on both sides by
isospectrality: in $\epsilon T$ the multiplicity of $+2$ is $h$
and that of $-2$ is $t+h$. In particular $q$ is odd.

**The two objectives agree.** As $\Delta=3q-2n/3\equiv-1\bmod6$,
either $\Delta\le-7$ or $\Delta=-1$. To exclude the latter suppose
$\Delta=-1$. This requires $|\det H|^2\ge B_*^2$. By (2),
$C=-6\epsilon t\ge5n/6-O(1)$, so $\epsilon=-1$.
In the $-1$ eigenspace of $\epsilon T$ there are $k$ pair differences
and $2h$ other orthonormal directions from hexagons, and likewise
for $\epsilon S$. The restriction of $H$ is a scaled unitary there
with squared scale $n+3$. The $k$ by $k$ block between normalized
pair differences has entries of squared modulus at most three,
since a pair-to-pair block commutes with exchange and its coefficient
is a difference of two roots. The remaining $2h$ columns have total
squared norm $2h(n+3)$. Hence
$$
 k(n+3)\le3k^2+2h(n+3).
$$
But $k=(n+3)/6$, so $2h\ge k/2$ and
$$
 t=q-2h\le 2n/9-1/3-(n+3)/12=5n/36-7/12.
$$
The next determinant term is decisive. The scalar inequality
$x-\log(1+x)\ge x^2/2-x^3/3$ for $x>-1$ gives
$$
 -\log(|\det H|^2/n^n)
 \ge\frac{9D}{2n^2}-\frac{9C}{n^3}
 \ge\frac{15}{2n}-\frac{12}{n^2}+\frac{63}{2n^3}.
$$
But $-\log(B_*^2/n^n)$ has the same first two terms and third
term $117/(4n^3)$, strictly smaller. This proves $\Delta\le-7$,
equivalently $Q\le Q_*-24$. Conversely, $|C|\le2b\le4n/3$ now
gives
$$
 -\log(|\det H|^2/n^n)\le
 \frac{15}{2n}-\frac{39}{2n^2}+O(n^{-3})
 <-\log(B_*^2/n^n),
$$
proving the strict comparison.

If $h=0$, the row norm on triangle constants in the normalized
triple bases gives $n-6\epsilon\le9t$ as each coefficient has
modulus at most three. The pair-difference space is an eigenspace
of $\epsilon T$ for $-1$, with no contributions from triangles.
In normalized pair-difference bases the entries of $H$ are differences
of two third roots by commutation with the exchange on pairs. Thus
$n-3\epsilon\le3k$. Using $2k+3t=n$ gives
$$ (n-6\epsilon)/9\le t\le(n+6\epsilon)/9 . $$
Hence $\epsilon=1$ and $t=(n-6)/9$, since $t$ and $(n-6)/9$
are odd and the interval has width $4/3$.

If $h>0$, the $+2$ eigenspace of $\epsilon T$ has orthonormal
basis given by the normalized alternating vectors on the hexagons.
On this space the entries of $H$ are alternating sums of six roots
and have squared moduli at most 27. Indeed apply $H$ to the
unnormalized alternating vectors and read the coefficient at a
single positive coordinate. Thus $27h\ge n+6\epsilon$.

Finally, each of the $+2$ and $-2$ eigenbases consists of
disjoint constant or alternating vectors. Together they use one vector of squared
length three per triangle and two of squared length six per
hexagon. Use identical unnormalized bases on both sides. On each
eigenspace the determinant of the restricted map is in
$\mathbb Q(\omega)$ and its norm is $(n\pm6\epsilon)$ to the
corresponding multiplicity, as the two basis Gram determinants
cancel. Since the sum of the multiplicities is odd, one of
$n+6,n-6$ must be a norm. This proves the theorem.
