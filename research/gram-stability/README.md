# Structure, construction and stability of low-energy ternary matrices

For an order-$n$ matrix $H$ over the third roots of unity let
$Q=\sum_{i<j}|(HH^*)_{ij}|^2$. A small $Q$ measures proximity to an
orthogonal basis. There are two different questions. How far apart
can good matrices be in their actual entries? When a Gram pattern is
specified, how much freedom remains in the matrix that realizes it?

## The cost of moving between exact matrices

For $X$ ternary Hadamard and $Y$ arbitrary at distance $t=pn$,
the [distance profile](paths.md) gives
$$
 Q(Y)/n^2\ge 3p(1-p),\qquad
 \frac{|\det Y|^2}{n^n}\le
 \left(1-\frac{3(n-t)}{n^2}\right)^t
 \le e^{-3p(1-p)} .
$$
For each fixed rational $0<p<1$ the first and last bounds are
the exact infimum and supremum over all orders. The proof moves
the determinant to a matrix indexed by the edits.

Every single-entry path between distinct exact matrices must
reach energy at least $(3/4-o(1))n^2$ and a determinant ratio at
most $e^{-3/8}+o(1)$. Both constants are sharp, even between
inequivalent matrices. For any exact endpoints at distance
strictly above $n$ and equal to $n+o(n)$, completing one rectangle
at a time attains both optimal profiles along a shortest path.

There are also [strict local maxima](far.md) with determinant
ratio tending to one whose distance to **every** exact matrix
is at least $n^{3/2-o(1)}$, at orders where exact matrices exist.
Even reducing their energy by a fixed fraction requires this
many changes. The construction replaces a unitary by a rank-one
map while preserving orthogonality between different groups.

## Recovery and completion

The [decoding theorem](decode.md) recovers an exact ternary
Hadamard matrix from any $t$ errors and $e$ erasures whenever
$2t+e<n$. The threshold is sharp. It uses rational linear
programs and requires no catalogue of matrices. If $Q<3n^2/4$
and there are no erasures, it gives the nearest exact matrix
or certifies distance at least
$(n+\sqrt{n^2-4Q/3})/2$ from all of them.

With $n-k$ mutually orthogonal rows and $k^2Q=o(n^2)$, the
[repair theorem](orthogonal-repair.md) shows that the second
outcome costs at least $(9-o(1))n$ energy. In particular for
$k=o(\sqrt n)$ and $Q\le(9-\epsilon)n$, at most two edits
are needed. Examples with only three missing rows have
$Q=9(n-3)$ and nearest distance exactly $n-3$. These examples
have completions, all of them far away.

For $3\mid n$ the [completion theorem](completion.md) gives
exactly one completion of $n-1$ or $n-2$ orthogonal rows,
up to phasing and permuting the new rows. With three missing
rows the complementary Gram decides between zero, one and three
completions. Sixth roots always suffice. A [signed construction](signed-three.md)
shows that even at orders admitting exact matrices, there can
be $n-3$ orthogonal rows admitting no further ternary row,
inside a matrix whose determinant ratio tends to one.

## The number of completions after random deletions

Delete a uniform set of $t=o(\sqrt n)$ rows of any ternary
Hadamard matrix. Call a triple closed if its entrywise product
is constant. Let $\mathcal H$ be the closed triples among the
deleted rows. With probability tending to one their incidence
graph is a forest and the number of completions is exactly
$$
             \sum_{M\text{ matching in }\mathcal H}2^{|M|},
$$
where a matching is any set of disjoint triples. We identify
permutations and third-root multiples of the added rows.
The [proof](forest-square-root.md) uses the identity
$w^2=\bar w$ for a ternary row and the expansion of a product
of two rows in the conjugate basis. Every new line belongs to a
single closed triple.

For $t=o(n^{2/5})$ the $L$ deleted closed triples are
[disjoint](critical-deletions.md) with high probability,
giving $3^L$ completions. At $t\sim c n^{2/5}$ each intersecting
pair replaces nine choices by five. The number of such pairs
has a Poisson limit when the total count of intersecting pairs
divided by $n^3$ has a limit.

If $t\sim c n^{1/3}$ and the fraction of pairs lying in a
closed triple tends to $\alpha$, then $L$ converges in law
to a Poisson variable of mean $\alpha c^3/6$. The limiting
probability of uniqueness is $e^{-\alpha c^3/6}$. Fourier
matrices are the worst case. Approaching that case forces
agreement with a Fourier matrix on all but $o(n)$ rows, up
to the usual equivalences.

At every sufficiently large power of three there are also
[matrices designed for unique recovery](large-rigid-deletions.md).
One family allows an arbitrary deletion of one row per part in
a partition into parts of fixed size. Another allows a uniform
random deletion of up to $cn/((\log n)^3(\log\log n)^2)$ rows
with probability of recovery tending to one, for an absolute
$c>0$. In both cases the only ternary lines orthogonal to all
the retained rows are those deleted.

For any $n-k$ orthogonal ternary rows, the
[partial recovery theorem](deletion-rigidity.md) shows that
if $k=o(\log n)$, deleting $n^{1/3-\epsilon}$ random rows,
$0<\epsilon<1/3$, creates no new admissible lines beyond
the deleted ones with probability tending to one.

## Comparing two matrices directly

[The distance theorem](separation.md) works without assuming a Gram
pattern. If two matrices have energy at most $E=o(n^2)$, their Hamming
distance is either $O(E/n)$ or at least $n-O(\sqrt E)$. In the first
range, when $E=O(n)$, a single array of complex numbers determines the
leading change of energy and log determinant for every bounded edit.
The array is $2H-HH^*H/n$. It gives a direct prescription for improving
entries by rounding.

[At the distance threshold](trades.md) there is an inverse theorem.
For two ternary Hadamard matrices differing at exactly $n$ sites, the
changes fill either one rectangle or three equal rectangles disjoint in
rows and columns. The proof gives the cross phases and a unitary that
implements the change. Both cases occur. For $t=n+o(n)$ and $E=o(n^2)$
put $\Delta=|t-n|+\sqrt E$. Either this description holds up to
$O(\Delta)$ exceptional entries or the difference has operator norm
$O((n\Delta)^{1/4})$. An explicit example with the entire diagonal
changed shows why this last alternative is essential.

The [linear error bound](repair.md) recovers a union of complete
rank-one rectangles with disjoint row and column sets up to
$O_\epsilon(E/n)$ errors throughout $t\le(4/3-\epsilon)n$ when
$E=o(n^2)$. A two-row example shows that this error scale is sharp
even for the support. The number of rectangles may grow.

For two **exact** ternary Hadamard matrices, the
[inverse theorem below distance four thirds of the order](second-distance.md)
forces every change to lie in a union of complete rank-one
rectangles of equal area, with disjoint row sets and disjoint
column sets. A test on their row sums suffices to construct the
trade. Every distance above $n$ exceeds $n+\sqrt n/2$.
When $n$ has no prime divisor congruent to one modulo three, the gap
extends up to $4n/3$. In particular the first two positive distances
at every order $3^r$ with $r\ge1$ are exactly $n$ and $4n/3$.

## Which distances actually occur?

Over all orders, [every rational ratio](spectrum.md) $t/n\ge4/3$
occurs. This is exactly the range when both change multipliers
occur. In $(1,4/3)$ both the [attained ratios](exact-lift.md) and
the omitted rational numbers are dense. For example $6/5$ cannot
occur. The finite list of integer candidates $(m,j)$ for a short
ratio $R$ comes from $m$ rectangles and the trace of an involution.
It satisfies
$$
 R=\frac{4mj^2}{m^2+3j^2},\qquad 1\le j\le m,\qquad j\equiv m\bmod2 .
$$
For each $0<\alpha<1/2$ the [converse construction](large-spectrum.md)
realizes **every** such pair with $m$ sufficiently large and
$1+m^{-\alpha}\le R<4/3$. Among distinct short candidate ratios
with $m\le M$, the fraction missed is between $c/M$ and
$M^{-1/2+o(1)}$ for some $c>0$ and large $M$. The
[lower bound](natural-gap.md) gives an infinite family of ratios
that pass the integer test and fail at every order. For example,
take $m=4j^2-1$ with any sufficiently large odd prime $j$.
Uniqueness of the two parameters prevents a larger array of
rectangles from realizing the same ratio.
The positive construction uses the ternary Hadamard orders from PR #2 as local
group sizes and absorbs the remainder in the constant directions.
In fact all these constructions can use **equal squares**.

The [projection theorem](projection-density.md) gives a test over
the real numbers. Put $d=m/j$ and $r=(m-j)/2$. Ask for a Hermitian
projection $P$ of order $m$ with diagonal $r/m$ and $dP_{ik}$ in
the triangle of third roots for all $i\ne k$. If the off-diagonal entries
can all be placed strictly inside, the [square construction](projection-squares.md)
realizes the distance exactly. If even the closed triangle is
impossible, the candidate is excluded. Both tests are finite
polynomial feasibility questions over the reals. The possible
gap is when every feasible projection touches the boundary.
The key step uses rotations of just two coordinates to approximate
a complex projection by one over $\mathbb Q(\omega)$ without
changing the diagonal or the projection equation.

The numerical spectrum is unchanged if distances are
[minimized over equivalences](equivalence-distance.md). Every
finite fixed-label configuration has an exact copy, in normalized
distances, among equivalence classes after sufficiently large
enlargement by a power of three.

The key construction realizes block averages. For any rectangular
matrix $A$ with entries in the triangle of third roots and in
$\mathbb Q(\omega)$, the [norm test](rectangular-lift.md) gives
an embedding with blocks of side $h$ in order $n=\lambda h^2$
for some $h$ **if and only if** $\lambda>0$ is rational and
$\|A\|_{\rm op}^2\le\lambda$. The [square lifting theorem](lifting-lemma.md)
removes denominators one prime at a time, completes the other
Fourier modes, then removes zeros and signs. These existence
proofs use very large auxiliary dimensions.

## Families of matrices

Use fixed labels here and divide distances by $n$.
Join distinct matrices when their normalized distance is below
$4/3$. The [determinant ratio](determinant-cycles.md) on each such
edge is determined by its two integers and its orientation. These
graphs are four-colourable. If we keep only edges of length
strictly between one and $4/3$, three colours suffice and there
are no triangles or five-cycles. The product of the ratios around
each cycle gives further arithmetic restrictions.

When this graph of distances below $4/3$ is connected, there is
an [exact test of bounded dimension](short-connected.md) for the
whole metric, including all longer distances. This is a rational
feasibility statement. For [closest neighbours](minimum-spheres.md)
with sparse overlaps the existence question reduces completely to
checking square classes of cycle products. A four-point example
shows why pairwise feasibility alone is insufficient. A separate
[linear test](star-metrics.md) handles a central minimum rectangle
with several strongly overlapping but mutually disjoint neighbours.

## Stability near paired matrices

A separate rectangle inequality applies to the paired examples below.
Allowing for one neutral change at the exceptional corner, let $t$ be
the distance to the nearer version. The energy increases by at least
$3t(n-t-8)$. At $n\ge51$, every matrix with $0<t\le n-10$ has strictly
smaller absolute determinant. At order 51 this covers up to 41 edits,
even when those edits destroy the entire Gram pattern.

## Reconstructing the factors from one Gram support

Let $n=2v+1\ge15$ be divisible by three. Suppose the graph of
nonorthogonal row pairs consists of a matching of $v$ edges joined to
one exceptional vertex, at the minimum possible energy $15v$ on this
support. [One-sided rigidity](rigidity.md) forces the column pattern,
the phases and a canonical border. In particular

$$
|\det H|^2=(n-3)^v(n+3)^{v-1}(n^2+3).
$$

[The inverse construction](switches.md) uses sums and differences
within pairs. It separates the phase of each two-by-two cell from a
signed support. Two independent phase changes on the resulting arrays
give the following results.

* At order 15 the zero pattern is the Fano plane. Every factor with this
  Gram pattern comes from the two switches, giving exactly **18** classes.
  The proof identifies the [stored representatives](../../outputs/extremizers_18.json).
  The reduction of all global maximizers to this support uses the
  [repository paper](../../paper/paper.tex).
* At order 51 a single [balanced weighing matrix](../../outputs/bw25_16.json)
  produces **1,930** inequivalent factors with $Q=375$ and squared
  determinant $48^{25}54^{24}\cdot2604$. The count uses an explicit
  orbit certificate. It is exact for this switched family.

Equivalence here allows row and column permutations and third-root
scalings. Conjugation and transposition are separate operations.
Global optimality and a complete list of paired factors at 51 remain
open in these arguments.
