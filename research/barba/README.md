# Barba equality with prescribed symmetries

[Problem 5](https://arxiv.org/pdf/2610.27175v3#page=11) asks whether an
odd order with square $2n-1$ always admits equality. At two orders singled
out in the survey, the following tests rule out specific symmetries of the
associated designs. Neither test decides unrestricted existence.

Run `python research/barba/orbits.py` from the repository root with standard
Python 3. The experiment is separate from the order-15 verification suite.

## Reduction

By [Browne et al., Theorem 12](https://arxiv.org/pdf/2104.06756#page=10),
a real sign matrix $X$ attaining Barba's bound can be normalized to have
$XX^T=X^TX=(n-1)I+J$. Apply the theorem to both orientations, since
signing rows preserves the column Gram and conversely. Thus $XJ=JX$
and, up to a global sign, every line sum is $s=\sqrt{2n-1}$.
The binary matrix $A=(J-X)/2$ has line sums $k=(n-s)/2$ and distinct
rows meet in $\lambda=k-(n-1)/4$ positions. The converse follows by
expanding the Gram. The parameters $(n,k,\lambda)$ are $(85,36,15)$
and $(145,64,28)$.

Take $n=5p$ and suppose the design admits an automorphism of order $p$.
Its permutations on rows and columns are conjugate as linear maps via
the invertible $X$. If $f$ rows are fixed, restriction to those rows
and one moving column orbit gives $p$ identical sign columns. Hence
$pf\leq\|X\|_2^2=2n-1<p^2$. Since $p$ divides $f$, both actions are free.

In cyclic coordinates each of the 25 blocks is circulant. Let $Q$ give
the number of ones per row in each block. Restricting $AA^T$ to the
orthonormal basis of normalized orbit indicators gives

$$
Q\mathbf 1=k\mathbf 1,\qquad QQ^T=(k-\lambda)I_5+p\lambda J_5.
$$

## Two exact tests

* **85, order-17 action.** The only sorted row types are $(4,7,7,9,9)$
  and $(5,5,8,9,9)$. No two rows, allowing all relative permutations,
  have dot product $255$. This excludes any such action.
* **145, order-29 action with a multiplier of order 7.** Assume an
  additional symmetry of order 7 conjugates the cyclic generator to its
  $a$-th power, where $a$ has order 7 modulo 29. It fixes all five orbits
  on each side setwise. On each orbit it acts as $x\mapsto ax+b$,
  so choosing its fixed point as origin makes it multiplication by $a$.
  Every block support is a union of the singleton zero and four
  seven-element orbits, with each orbit optional. Of five possible
  quotient row types only $(8,14,14,14,14)$ survives. The weight-8
  positions must be distinct across rows by the dot product equation.

For the latter test, a row of five supports $(S_j)$ passes if
$\sum_j|S_j\cap(S_j+t)|=28$ for all nonzero shifts. For two rows use
$\sum_j|S_j\cap(T_j+t)|=28$ even at zero. It suffices to check one shift
per multiplier orbit. Of $4\cdot6^4$ rows with the small support first,
1,296 pass. For the first row only, scale all coordinates to fix its
nonzero small orbit and sort the other four supports by permuting column
orbits. This leaves 30 choices. Across them there are 218 compatible
second rows and **zero compatible triples**. Thus this symmetry cannot
give the five rows required. The same group of order 203 was studied in
1988 ([R. Gjergji's bibliography, p. 2](https://kms-ks.org/wp-content/uploads/2019/03/r.pdf#page=2)).
We make no priority claim.

The next useful test at 145 is to retain the 29-cycles alone. For
example, $Q=14J_5-6I_5$ passes the quotient equations. Lifting it to
supports without the multiplier requires a substantially larger
correlation search. At 85 a smaller symmetry or an entirely different
construction is needed.
