# Structure, construction and stability of low-energy ternary matrices

For an order-$n$ matrix $H$ over the third roots of unity let
$Q=\sum_{i<j}|(HH^*)_{ij}|^2$. A small $Q$ measures proximity to an
orthogonal basis. There are two different questions. How far apart
can good matrices be in their actual entries? When a Gram pattern is
specified, how much freedom remains in the matrix that realizes it?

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

The [construction from the compressed equation](exact-lift.md)
shows how strongly this depends on the order. For every $p=9^r$,
$r\ge1$, there are two exact ternary Hadamard matrices at distance
$$
 t=n\frac{p(p+3)}{p^2+3/4}>n.
$$
Thus $t/n$ approaches one from above. We prescribe a small matrix
of block averages first, complete it on the other Fourier modes,
then remove zeros and signs while preserving those averages. The
result is an existence proof with very large auxiliary dimensions.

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
