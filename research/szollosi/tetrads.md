# Why large components have two-coordinate roots

Here is the structural step in [selecting flat columns](frames.md).
We need it only for components admitting a full orthogonal basis
of roots. Under precisely that hypothesis a short argument over
four elements suffices.

**Lemma.** Take a positive definite integral Hermitian lattice
over $E=\mathbb Z[e^{\pi i/3}]$ with no vector of squared length
one. Call vectors of squared length two roots, identifying unit
multiples. Suppose one connected component for nonorthogonality
of roots spans dimension $r>8$ and contains $r$ mutually orthogonal
roots. Then in suitable orthonormal coordinates its lines are
exactly

$$
e_i+e_j,\ e_i-e_j\qquad(i<j).
$$

## 1. The code of a component

Restrict the lattice to the complex span of the component.
Every root there belongs to the component, since it has a
nonzero pairing with some member of the given basis
$f_1,\ldots,f_r$. Every lattice vector in the span has the form
$\sum_i a_i f_i/2$ with $a_i\in E$, by taking pairings.

The possible coefficient vectors reduced modulo 2 form a linear
code over $E/2E=\mathbb F_4$. Any lift of a codeword is allowed,
since changing $a_i$ by a multiple of two adds a lattice vector.
The code is Hermitian self-orthogonal by integrality of
$\sum_i\bar a_i b_i/2$. Its words have even weight. A word of
weight two, lifted by units, would give a vector of squared
length one.

A root has $\sum_i N(a_i)=4$. A single entry of norm four gives
one of the $f_i$ up to a unit. The possibility $3+1$ would give
weight two. The remaining roots are exactly the unit lifts of
words of weight four. We call their four-element supports
tetrads. They connect all $r$ positions, since otherwise the
root graph would split.

There is only one word up to scalar on a given tetrad. Two
nonproportional words would have a nonzero combination of
weight at most three. Two different tetrads cannot intersect
in one position by orthogonality. On an intersection of size
two the restrictions are proportional, since the two summands
of the Hermitian product must coincide in characteristic two.
Cancelling those positions gives the symmetric difference as
another tetrad.

## 2. Overlap in three positions gives a small component

Suppose two tetrads meet in three positions. On their union
the words can be put, by scaling positions and permuting, in
the form

$$
(1,1,1,1,0),\qquad(1,a,a^2,0,1)
$$

with $a$ of order three in $\mathbb F_4$. Indeed the three
nonzero terms of a zero sum have to be distinct. Every two
columns of this two-row matrix are independent, so any word
meeting the five positions must use at least three of them
by orthogonality.

If a tetrad goes outside, it adds just one position. The
three rows now span a self-dual code on six positions, of
minimum weight at least four. The restriction of any further
word to these six positions belongs to that code. Thus no
tetrad can connect them to any more positions. This would
give $r\le6$.

## 3. Paired positions

All distinct tetrads therefore meet in zero or two positions.
Two meeting tetrads and their symmetric difference give all
unions of two among three disjoint pairs. Enlarge this to a
maximal collection of pairs $P_1,\ldots,P_b$ such that all
unions of two are tetrads.

Every tetrad $T$ has the same parity of intersection with
each $P_i$, by even intersection with $P_i\cup P_j$. In the
even case, if it meets the collection it is either one of the
known unions or consists of one pair and two outside positions.
The latter would enlarge the collection by symmetric differences.

In the odd case it uses one position of every pair, so
$b=3$ or $4$. To see the size restriction here, use the
**binary** vectors of supports. All are mutually orthogonal
over $\mathbb F_2$, including each with itself.

* With four pairs, the unions of two span dimension three.
  Adjoining the odd tetrad gives a binary self-dual code of
  length eight, of minimum weight four. Indeed its new words
  have exactly one position in every pair. No tetrad can
  connect these eight positions to the outside.
* With three pairs the odd tetrad adds a seventh position.
  Together the supports give a binary code of dimension three
  whose seven nonzero words all have weight four. Its generator
  columns are the seven distinct nonzero binary triples, as one
  sees by taking $P_1\cup P_2,P_1\cup P_3,T$ as rows. Hence
  its dual has minimum weight at least three. A tetrad expanding
  this union can add just one position. It then gives a
  self-dual code on eight positions of minimum weight four.
  Indeed its sum with any old nonzero word has weight at least
  four by even intersection and the new position. Again
  there is no further expansion.

This excludes odd intersections for $r>8$. By connectedness
every position is paired and the tetrads are precisely all
unions of two pairs.

## 4. The actual directions

On each pair the ratio of the two nonzero entries is the
same in all words on tetrads using that pair, by proportionality
on the intersection. Scale the basis roots by units to make
the two entries equal modulo 2. Scale the pairs together so
that on every union with the first pair the word can be taken
to have all four entries one. Cancelling the first pair now
gives the same normalization on every other union.

The unit lifts of the residue one are $1,-1$. Thus up to
scaling, in addition to the $f_i$ we have all half sums with
independent signs on the four positions of a pair of pairs.
For each paired $f_i,f_j$ use $(f_i+f_j)/2,(f_i-f_j)/2$ as
two orthonormal coordinates. The old $f_i,f_j$ supply the two
lines on these coordinates. The half sums supply both lines
on every two coordinates coming from different pairs. This
proves the lemma.
