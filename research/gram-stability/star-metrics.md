# A linear test for large overlaps between minimum rectangles

Consider a centre $X$ and several pairs $Y_i^+,Y_i^-$ with
$X,Y_i^+,Y_i^-$ at normalized distance one from each other.
Prescribe distances $2-2c_{ij}$ between equal signs in distinct
pairs and $2-c_{ij}$ between opposite signs, where $0\le c_{ij}\le1/3$.
The [triangle theorem](determinant-cycles.md) forces each pair to
switch the same rank-one rectangle of $X$ in the two directions.
Different pairs have different rectangles since all points are
distinct. This note uses the fixed-label metric.

## Strong intersections are nested

Write $I_i,J_i$ for the two sets of rectangle $i$.
The shared area for a pair of rectangles is $n c_{ij}$ from the
two distances. On a positive overlap the identity
$$
 c_{ij}=\frac{|I_i\cap I_j|^2}{|I_i||I_j|}
       =\frac{|J_i\cap J_j|^2}{|J_i||J_j|}
$$
follows from the [inner product identity](minimum-spheres.md)
in Section 2 there. Indeed $X/\sqrt n$ sends each normalized
phase indicator on the column set to the corresponding one on
the row set. Taking inner products gives the formula since
the phases are proportional on each intersection.

Suppose two rectangles of area $n$ overlap in area $cn>0$.
If a row belongs to the first but not the second, its inner product
with the right singular vector of the second rectangle is zero.
Yet on their common columns all summands have the same phase,
by rank one and the existence of a common row. Orthogonality of
third-root sums requires exactly equal counts of all three phases.
Thus at most a third of the second rectangle's columns are shared.
The same argument applies with the roles reversed and to columns.

If neither row set contains the other then at most a third of each
column set is shared. The formula above gives
$c\le1/9$. Otherwise, say $I_1\subset I_2$, the same formula gives
$c=|I_1|/|I_2|$ and forces $J_2\subset J_1$. For distinct rectangles
$c\le1/3$ by the preceding argument. Consequently every $c>1/9$
forces nesting in opposite directions. Along any such increasing
chain the overlaps between nonconsecutive terms are products of
the consecutive overlaps. In particular among any three distinct
rectangles at least one pair has $c\le1/9$.

## One centre rectangle and disjoint leaves

Take a distinguished rectangle and $k$ others. The latter have
pairwise overlap zero. Let the overlaps with the distinguished one
be rational numbers $c_i\in(1/9,1/3]$. Write
$$
 b=1-\sum_i c_i,\qquad
 \mathcal A=\left\{a\in(\{0\}\cup\mu_3)^k:
                    -\sum_i c_i a_i\in b\mathcal T\right\},
 \qquad \mathcal T=\operatorname{conv}\mu_3 .
$$

**Theorem.** The corresponding configuration exists exactly when
$b\ge0$ and the finite linear system
$$
 \operatorname{diag}(1/c_i)-J=\sum_{a\in\mathcal A} w_a\,aa^*,
 \qquad w_a\ge0 \tag{1}
$$
is feasible. For $b=0$ the set $b\mathcal T$ means $\{0\}$.
Feasibility over the reals suffices, since in the basis
$1,\omega$ this is rational linear programming.

**Necessity.** Every leaf nests with the distinguished rectangle.
All nest in the same direction, since leaves on opposite sides
would intersect. Transpose if necessary so that the leaf row sets
are contained in the distinguished row set $I$ and the leaf column
sets contain the distinguished column set $J_0$. The leaf rows are
disjoint. Relative to $|I|$ their masses are $c_i$, leaving $b$.
Give column sets masses relative to $|J_0|$.

Dephase $X$ so the distinguished rectangle is all ones. On leaf
$i$ the rows agree throughout its column set since they agree on
$J_0$. Record their common value at a column as $a_i$, recording
zero for a column outside this leaf. This is also the average on
its row set, since the rectangle saturates the norm. On $J_0$ the
record is all ones. Disjoint leaf rows imply that the corresponding
column vectors are orthogonal, since $X/\sqrt n$ preserves their inner
products. Their squared norms in the chosen units are
$1/c_i$. This gives (1), with $w_a$ the mass of columns outside
$J_0$ having record $a$. The average over $I$ at each such column
is zero by saturation of the distinguished rectangle. The residual
rows must therefore contribute $-\sum_i c_i a_i$, proving
admissibility.

**Sufficiency.** Choose rational weights in (1). Form rows of masses
$c_i$ and if $b>0$ one more of mass $b$. Give a distinguished
all-ones column mass one and give the remaining columns masses
$w_a$, dropping zeros. Use the records $a$ in the first $k$ rows,
and put $-\sum_i c_i a_i/b$ in the residual row when present.
All entries belong to $\mathcal T\cap\mathbb Q(\omega)$.

Multiply entries by the square roots of their row and column
masses. The first $k$ rows are orthonormal by (1). If $b>0$
the last row is the residual from projecting the unit coordinate
vector of the distinguished column off the first $k$ rows, divided
by $\sqrt b$. Indeed the projection coefficients are $\sqrt{c_i}$,
and the residual has squared norm $b$. Thus the weighted operator
has norm one. Clear the masses by a common factor $h$, expand to
constant blocks, and apply the [rectangular norm test](rectangular-lift.md)
at scale $h^2$. The distinguished column and all rows give the
first minimum rectangle. Row $i$ and its nonzero columns give a
rank-one minimum rectangle because its nonzero column mass is
$1/c_i$. Each rectangle may be switched in either direction by
saturation, proving the assertion.

## Equal overlaps

For $k\ge3$ and $c_i=1/\alpha$ in the stated range, (1) is
equivalent to the simple test
$$
 \alpha=k\quad\text{or}\quad \alpha\ge k+1.
$$
Indeed $b\ge0$ gives $\alpha\ge k$. If $0<\alpha-k<1$ each
admissible column has $\left|\sum_i a_i\right|<1$, forcing this
Eisenstein integer to vanish. But the left side of (1) does not
annihilate the ones vector.

For $\alpha=k$, use the uniform average of $aa^*$ over columns
with three nonzeros, one each of $1,\omega,\omega^2$. Symmetry,
zero sum and trace three make this a positive multiple of $kI-J$.
For $\alpha\ge k+1$, this same average remains available.
It suffices to combine it with another permutation-invariant average
having ratio
$\mathbf1^* A\mathbf1/\operatorname{tr}A$ at least
$(\alpha-k)/(\alpha-1)$, then match the trace. Indeed this ratio
and the trace determine a permutation-invariant Hermitian matrix,
and the ratio in a positive mixture is the trace-weighted average.
For $1\le\alpha-k<2$ use columns with entries $\omega,\omega^2$
on two distinct coordinates and zero elsewhere. These are admissible
since their sum is $-1$, and give ratio $1/2$, sufficient for
$k\ge3$. For $\alpha-k\ge2$ the coordinate vectors are admissible
and give ratio one. This proves the test.
