# The order-511 Ehlich problem as a lattice construction

[Problem 6 of Egan et al.](https://arxiv.org/pdf/2610.27175v3#page=11)
asks whether any real sign matrix of order $n>3$ congruent to
three modulo four attains the Ehlich bound. At 511 the optimal
block Gram has seven groups of 73. Its three eigenvalues are
$508=4\cdot127$, $800$ and $289$. The first acts on the space
of vectors whose sum in each group is zero.

After normalization, changing signs to binary entries divides the
first eigenvalue by four. This gives a construction over
$\mathbb F_{127}$. The first construction covers arbitrary
solutions. A second one makes a simultaneous cycle of the seven
groups explicit.

* [A balanced square](basis.md) reduces the whole design to two
  independently chosen orthogonal matrices of order 252 over
  $\mathbb F_{127}$ and a binary corner of order 252. The only
  remaining test is that the resulting residues be binary.
  Alternatively, choose 36 columns in each of the seven groups
  with joint projected rank 252. All further columns can be
  constructed individually from 252 bits each. Every complete
  design admits these choices, even with a specified position
  excluded in each group.
* [Cycling the seven groups](seven.md) gives just two possible
  group profiles and a cyclotomic isometry in dimension 73.
  Its trace forces the binary alphabet. After fixing the integral
  quotient, three ordinary subspaces over $\mathbb F_{127}$
  suffice. Each fiber has at most one answer, determined by at
  most 36 of its sets. Answers for any 72 fibers force the last.
* [Eight affine planes](planes.md) construct a quotient $T$ of
  order 73 with entries from 0 to 7, line sums 247 and both
  Gram matrices $127I+834J$. A [splitting into binary layers](layers.md)
  realizes this quotient, the 49 block line sums and the
  intersections inside every seven-element fiber on **both**
  sides of a square of order 511. The individual products
  between different fibers remain to be realized.
* [Two full groups](two-groups.md) give **146 binary columns**
  at 511. Three equal blocks in the first group turn the second
  construction into a linear equation and a coloring. Two short
  tables check the new intersections. The two groups have combined
  projected rank 144 over $\mathbb F_{127}$, leaving a split quotient
  of dimension 216. The other five groups need no symmetry.
* [The first group](starter.md) gives 73 explicit **binary**
  columns at order 511. Four difference counts verify the Gram
  matrix. The construction reduces a new column to four blocks
  and a flow problem. After fixing the first group, the remaining
  space has dimension 360. Every maximal isotropic choice there
  passes the local tests, yet a proportion less than $2^{-739}$
  even allows a 74th column for this table.
* [The two norm equations](arithmetic.md) handle the whole seven-group
  family. They characterize rational solvability and construct an
  integral table of block sums. At 511 **every** allowed table and
  isotropic subspace can occur together in an exact rational Gram
  factor with denominators avoiding any prescribed finite set of
  primes. At every admissible order a short vector gives a choice of
  subgroup that can never occur in an integral factor.
* [Growing an arithmetic solution](families.md) puts **every** solution
  of the two norm equations on a Pell sequence of increasing orders.
  It preserves the norm representations and the table of block sums
  modulo any chosen integer. In each such nonempty residue class
  every polynomial identity on the five arithmetic parameters follows
  from the two norm equations.
* [The rank test](marked.md) keeps arbitrary partial columns fixed.
  All local integrality conditions reduce to linear independence of
  at most seven deficit vectors, one per group. The proof uses a
  primitive family of orthogonal vectors with characteristic sum.
* [Recovering the seven simplices](roots.md) gives a necessary and
  sufficient condition on one 252-dimensional totally isotropic
  subspace. Any 504 independent roots of its lattice force the whole
  root system $A_{72}^{\,7}$ by the determinant $73^7$. A test on seven
  residue columns then recovers the binary matrix, uniquely up to
  column order.
* [Completing partial arrays](completion.md) starts with the small
  table of block sums instead. All binary columns supplied by a single
  isotropic subspace fit together. Finding 504 of them suffices for 511.
  With eight missing there is an exact parity test. Up to nine missing,
  a completion is unique if it exists, for fixed row groups and table.

These written proofs describe all normalized solutions and explain
the gap between local integrality and a sign matrix. They leave open
whether there is a solution at 511.

## A consequence for symmetries

The same subspace gives a short proof of the obstruction that motivated
this problem. Every prime dividing the signed permutation automorphism
group of a solution at 511 belongs to $\{2,3,5,7\}$.

**Proof.** If a larger prime $\ell$ divides the group order, take an
element of order $\ell$ by Cauchy's theorem. Write it as $PX=XQ$
in the sign normalization of [the first note](roots.md).
Both signed permutations preserve the Gram $508I+4HH^T-J$.
Absolute entries distinguish the groups. After removing the underlying
permutations, all signs on each side agree because all Gram entries
are nonzero. Odd order forces positive signs. Each group is fixed
setwise since $\ell>7$, so $\ell\le73$. Both sides move coordinates
by invertibility.

Let $f_i$ count fixed rows in group $i$, $f=\sum f_i$ and $h=\max f_i$.
The fixed rows on a moving column orbit give $\ell$ identical sign
columns. Their squared operator norm is $\ell f$, while the row Gram
restricted to the fixed rows is bounded above by $(508+4h)I$.
Writing $r=73\bmod\ell$ gives $f\ge6r+h$, so

$$
(7\ell-4)r\le508.
$$

For $\ell=11,13,17,19,23,29,31$ the left sides are respectively
$511,696,575,2064,628,2985,2343$. For $37\le\ell\le71$ we have
$r\ge2$ and $2(7\cdot37-4)=510$. At 73 there can be no fixed group
pointwise, since $73\cdot73>508+4\cdot73$.

Hence $P$ acts by seven 73-cycles. The subspace $C=AL/127L$ of
the first note is $P$-invariant and self-dual in the zero-sum space.
Extend scalars to an algebraic closure of $\mathbb F_{127}$. On this
space each nontrivial 73rd root $\zeta$ occurs with multiplicity seven,
and the dot product pairs its eigenspace perfectly with the one for
$\zeta^{-1}$, annihilating all others. The action is diagonalizable
since $127\ne73$. Self-duality forces the dimensions of the two parts
of $C$ to sum to seven. But $127^{18}\equiv-1\pmod{73}$, so a power
of Frobenius interchanges the two parts of the subspace defined
over $\mathbb F_{127}$. They have the same dimension, a contradiction.
