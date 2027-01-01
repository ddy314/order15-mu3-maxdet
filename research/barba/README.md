# Barba equality for every even prime power and a lower bound at order 85

[Problem 5 of Egan et al.](https://arxiv.org/pdf/2610.27175v3#page=11)
asks whether the real Barba bound is attained whenever $2v-1$ is a
square. Write $\sqrt{2v-1}=2q+1$ with $q\ge2$.

**[The construction for even prime powers](even.md)** gives a
symmetric $(2q^2+2q+1,q^2,q(q-1)/2)$ design for every $q=2^e$.
In particular at $q=8$ it gives all 145 blocks, with size 64 and
intersection 28. The resulting real sign matrix has Gram
$144I+J$, proving

$$
\boxed{D_{145}=17\cdot12^{144}.}
$$

Label the affine lines avoiding the origin by the nonzero points
of a binary field plane. The square of the incidence matrix $C$
counts intersections of lines and conics. The pairs with a single
intersection are exactly the ones of $C$. Thus the two matrices
$(C^2\pm C)/2$ required by orthogonality are binary. A Hadamard
border completes the construction. The proof includes the
required Hadamard orders and the determinant upper bound.

With the [odd prime power construction](permutations.md) this
covers every prime power $q$.

**Order 85.** For $q=6$ the [explicit sign matrix](order85.md)
improves the [listed lower bound](https://leapsinbounds.org/constants/hadamard-maxdet-85/)
from $4509$ to $4599$ in units of $21^{40}2^{84}$. Thus

$$
\boxed{\frac{73}{7}\,84^{42}\le D_{85}\le13\cdot84^{42}.}
$$

The nine points of the affine plane of order three give nine
orthogonal rows. We construct the other 76 using a character
table and seven rows of sixth roots of unity. The first 84
columns have Gram $84I+J$. With this Gram and even one absolute
row sum of 30 on those columns, [Section 5](order85.md#5-a-sharp-bound-from-a-single-row)
proves that $4599$ is optimal. All other rows and the last column
may vary. Without the row restriction, the only larger candidates
for an optimal last column under this Gram are $4662$ and the
Barba value $5733$. Whether either occurs at 85 remains open here.

**How many optimal matrices?** At 145 one [explicit family](count.md)
gives exactly

$$
333\,380\,745\,157\,439\,989\,481\,472\,000
$$

classes even under signed row and column permutations and
transposition. In general for $q=2^e\ge8$ the [recognition
theorem](recognition.md) recovers the plane and the hyperplane
systems from the unlabelled design. The logarithm of the number
of classes is at least $(1/4-o(1))v\log v$ along this sequence.
The proof distinguishes rows from columns by four-term binary sums.

## Building the rows

**A common basis at 85.** In every full design there are
[42 blocks independent at both primes](half.md), even when a
specified block must be omitted. Start with any such partial
family. It suffices to give 36 more blocks, testing each only
against the original 42. All solutions fit together and give
the unique completion. This criterion uses no symmetry.

**A small prescribed border.** For even $q$ a Hadamard matrix
of order $2q+4$ supplies $2q+3$ initial blocks. In every
completion the remaining square is a [group-divisible
design](divisible.md). Its row products alone suffice to
reconstruct the two partitions and fill the border. At order
85 only 28 interior rows need to be selected jointly.

With cyclic development in each group, a [cyclotomic
isometry](cyclotomic.md) and one congruence force the binary
alphabet by equality of traces. This gives a full construction
at 41. At 85 it suffices in this class to choose seven vectors
of length 14 together and six more individually. An
[example of the seven vectors](seven.md) realizes both ranks
and gives 50 blocks. We prove it has exactly eight further
solutions beyond its 42-block basis.

**Orthogonal families.** Delete a sign column and suppose the
remaining Gram matrix is $(v-1)I+J$. The [last-column theorem](last-column.md)
determines the largest possible determinant and splits the rows into
two orthogonal families. At 85 and 145 there are explicit gaps below
equality under this Gram hypothesis. For a construction, one can
first pick 36 orthogonal rows of length 84 with column sums six,
then find 42 orthogonal sign vectors in a prescribed subspace.
At 145 the two counts are 64 and 74.

**A forced Hadamard matrix.** For even $q$, first specify all
blocks avoiding a point using a rectangular design and a square
matrix. The [corner theorem](corner.md) recovers the remaining
$q^2\times q^2$ sign corner by a matrix product. Its entries are
signs exactly when a divisibility test passes, and the Gram
identities then make it a regular Hadamard matrix. The reverse
construction leaves an isometry in dimension $2q$.

[Four short words](corner-examples.md) give 49 initial blocks
at 85 and 81 at 145. At 85 evaluation at four origins explains
why the printed input cannot extend. At 145 the rows for a
completion have a prescribed pattern on 20 four-entry cells.
It suffices to construct 57 of these rows satisfying linear
conditions using moduli 20 and 4.

**Four independent word problems at 145.** A
[choice of the cell pairings](words.md) makes each further block
equivalent to a type and five letters from a four-element alphabet.
In each type the tests are linear equations and one quadratic
on ten bits. Nine compatible words in a type recover all sixteen.
An [explicit input](word-example.md) realizes a whole type and
has an exact maximum of 97 blocks. It uses different starting
blocks from the tensor example below.

**Projective planes.** For prime powers $q$ a
[projective plane and a weighing matrix](plane.md) give
$q^2+q+1$ blocks. The possible new blocks correspond exactly
to sparse integral vectors satisfying linear conditions. At 145
the note gives 73 initial blocks and a sufficient test involving
65 orthogonal vectors of weight eight in dimension 72.

For odd prime powers we specify a starting array for which **every**
completion is given by [permutation matrices](permutations.md).
The identity choice recovers the known existence result. Independent
permutation choices give at least $(1+\lfloor q/2\rfloor)(q!)^q$
completions on the same labeled points for $q\ge5$.

**An example at 85.** Four short [rows of sixth roots](triples.md)
specify 36 blocks through one point. Every possible further block
is constant on 28 triples. The largest extensions have 60 blocks
and correspond to real Hadamard matrices of order 28 with four
rows whose product sums to $\pm20$. We give such a matrix.
Deleting any one of the 24 new blocks gives a family passing
every local integrality test.

**A different starting family at 145.** The [tensor square](tensor.md) of an array
from the affine plane of order three yields 81 blocks. We add 36
more and prove that the largest extension has 120 blocks. At 119
all the local integrality tests below still pass. At 120 no point
pair occurs more than 27 times.
The upper bound is specific to keeping those 117 blocks.

## Completing partial designs

**Completion.** Take $k$-subsets of a labeled $v$-set with every two
meeting in exactly $\lambda$ points. Any $v-7$ such subsets extend to
a symmetric design. The guarantee is sharp in the family. The
[completion proof](completion.md) also gives an exact test with eight
missing blocks, and counts the completions with at most seven missing
at order 85.

| Order $v$ | $k$ | $\lambda$ | $d=k-\lambda$ | Enough blocks | Number of completions at that threshold |
|---:|---:|---:|---:|---:|---|
| 85 | 36 | 15 | 21 | 78 | One or two, decided by rank modulo three |
| 145 | 64 | 28 | 36 | 138 | One per admissible extension of the given residues |

**Local integrality.** Keep any partial design fixed. Ask for an
exact rational Gram factor whose denominators avoid any prescribed
finite set of primes. The [local criterion](local.md) reduces this
to primitivity of one vector. Through eight missing blocks it is
equivalent to actual completion. With nine missing it can pass even
when only one more block is possible. A 25-point example proves
this by three congruences.

**Root lattices.** In the zero-sum space modulo $d$, start with a
self-dual subgroup on which the quadratic form $\sum x_i^2/2$
vanishes. All blocks whose centered residues lie in this subgroup
already have the right intersections. Alternatively [recover the
whole simplex from the roots](roots.md) of the associated lattice.
This uses a connected spanning set of roots and one residue check.
At 145 the ordinary simplex scaled by six shows why the residue matters.

All results here are written proofs. The partial families at 145
illustrate completion questions for specified blocks. The
[full construction](even.md) chooses its own initial blocks.

## From signs to designs

By [Browne et al., Theorem 12](https://arxiv.org/pdf/2104.06756#page=10),
an equality matrix $X$ can be normalized to have
$XX^T=X^TX=(v-1)I+J$. Row operations of this kind preserve the
column Gram and conversely. Thus $X$ commutes with $J$ and, after
a global sign, every line sum is $2q+1$. For $A=(J-X)/2$ this gives

$$
v=2q^2+2q+1,\qquad k=q^2,\qquad
\lambda=q(q-1)/2,\qquad d=q(q+1)/2,
$$

$$
A^TA=AA^T=dI+\lambda J,\qquad
A\mathbf1=A^T\mathbf1=k\mathbf1.
$$

Conversely, $v$ incidence columns of weight $k$ meeting pairwise
in $\lambda$ positions have the indicated column Gram.
For $X=J-2A$ this gives $X^TX=(v-1)I+J$ and therefore equality.

## A consequence at 85

The subgroup viewpoint also explains why an order-17 automorphism
is impossible. Suppose it acts on the design. On points and blocks
the permutations are similar via $X$. If $f$ points are fixed,
the restriction of $X$ to them and one moving block orbit consists
of 17 identical columns. It has squared operator norm $17f\le169$.
As $17\mid f$, there are five free point orbits.

The centered blocks span a self-dual subspace of the zero-sum space
over $\mathbb F_3$ by [Section 2 of the proof](completion.md).
This subspace is invariant. Averaging the 17 powers of the permutation
is a self-adjoint projection, so its fixed part is self-dual in the
fixed space. Indeed a fixed vector pairs with every vector just as
it pairs with its average. The fixed space is the zero-sum space
on five orbit values with dot product multiplied by 17. Its
determinant is $17^4\cdot5$, a nonsquare modulo three. A split
four-dimensional form has square determinant, a contradiction.
