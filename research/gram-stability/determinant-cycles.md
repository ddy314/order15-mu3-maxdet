# A determinant constraint on the entire short-distance graph

Let a finite family of distinct ternary Hadamard matrices have
common order $n$. Draw edges at normalized Hamming distances
$R<4/3$, directed towards the matrix obtained by multiplying
the changed entries by $\omega$. This direction is well-defined by
[the short-distance theorem](second-distance.md).
For each edge take its rectangle count $m$ and trace integer $j$,
so
$$
 d=m/j,\qquad d^2=4m/R-3,\qquad j\equiv m\pmod2 .
$$
There are only finitely many numerical choices per edge. Write
$\delta=\omega-\omega^2$.

**Theorem.** In traversing a cycle, give each edge sign $+1$ when
traversed in its own direction and $-1$ otherwise. Then
$$
 \prod_e\left(\frac{d_e+\delta}{d_e-\delta}\right)^{\pm j_e}=1. \tag{1}
$$
This test only uses the lengths, a finite list of parameters and the edge
orientations. In particular the following are necessary.

* Two matrices joined by any path of unit-distance edges cannot
  have distance strictly between one and four thirds.
* If a nonunit short length admits a unique numerical pair $(m,j)$,
  all edges of this length form a bipartite graph. They are still
  bipartite after contraction of every unit-distance component.
* Every prime in the reduced denominator of a short length is
  $1\bmod3$. If it occurs on one edge of a cycle, it must divide
  $b_f^2+3c_f^2$ on at least one other edge, where $d_f=b_f/c_f$
  in lowest terms. The latter test can also detect cycles involving
  different lengths.

## The determinant ratio

For an oriented edge $X\to Y$ apply common row and column
permutations and phase scalings to put its changed rectangles in
the form $1\to\omega$. This preserves $\det Y/\det X$. On the
indicator spaces the two compressed matrices, up to the same scalar,
are $B=I+\bar\omega C$ and $B'=B+(\omega-1)I$, where $C$ is
Hermitian with eigenvalues $(1\pm d)/2$. On the complementary
spaces the matrices coincide. Now $B+B'=\bar\omega(2C-I)$ and
$B'-B=-\bar\omega\delta I$. Thus on the lower eigenvalue
the factor in the determinant ratio is $(d+\delta)/(d-\delta)$
and on the upper eigenvalue it is the reciprocal. The lower
multiplicity exceeds the upper by $j$, proving
$$
 \det Y/\det X=\left(\frac{d+\delta}{d-\delta}\right)^j .
$$
Multiplication along a cycle proves (1).

At distance one the two possibilities $(m,j)=(1,1),(3,1)$
give $\omega,-\bar\omega$, respectively. At strictly larger
short distances $m\ge4$, so $d^2=4m/R-3>9$. The argument of
$(d+\delta)/(d-\delta)$ is strictly between zero and $\pi/3$.
It cannot be a root of unity, since the only roots of unity in
$\mathbb Q(\omega)$ are the sixth roots. For instance an element
of finite order has real rational algebraic integer trace to
$\mathbb Q$, hence trace in $\{0,\pm1,\pm2\}$, and trace zero
would give $\pm i$ outside the field. This proves the first
assertion. For the second, any cycle involving just the indicated
length and unit edges must traverse equally many nonunit edges
in both directions. In particular every such cycle has an even
number of nonunit edges. The same holds for closed walks and gives
the assertion after contraction.

Write $d=b/c$ in lowest terms. The reduced denominator of
$R=4mc^2/(b^2+3c^2)$ divides $b^2+3c^2$. A factor two in this
last expression occurs only for $b,c$ both odd, in which case
the expression is four modulo eight. A factor three can occur
only once and then divides $b$, hence $m$. Both factors cancel.
At any remaining prime divisor $p$, $-3$ is a nonzero square
modulo $p$, giving a nontrivial third root of unity, so $p\equiv1\bmod3$.
To see the cycle constraint clear the denominators in (1).
Reduce the resulting identity modulo $p$, sending $\delta$ to
$b/c$ of the chosen edge in $\mathbb F_p$. This is a valid
specialization because $\delta^2=-3$ and $p$ is odd. Exactly
one of $b\pm c\delta$ vanishes there. Some factor on the opposite
side must vanish, which implies the required divisibility.

## Absolute bounds on the short-distance graph

**Every short-distance graph is four-colourable.** Delete the
single-rectangle unit edges. The remaining graph is three-colourable
and has no odd cycle shorter than seven. Every four-cycle of this
remaining graph traverses two edges in each direction. These
assertions do not require the individual numerical pairs to be
unique or the edge lengths to be equal.

Indeed $R<4/3$ gives $m^2>3j^2(m-1)$. For $m>1$ this implies
$3j^2<m+1+1/(m-1)$. Since $m\equiv j\pmod2$, we get
$m\ge3j^2$. Thus for every edge with $m>1$ the positive angle
of the determinant ratio is
$$
 \theta=2j\arctan(\sqrt3/d),\qquad
 \frac{\sqrt3}{2}<\theta<\frac{2}{\sqrt3}.
$$
The upper bound follows from $\arctan x<x$ and $d\ge3j$.
For the lower bound use $\arctan x>x/(1+x^2)$, giving
$\theta>(\sqrt3/2)R\ge\sqrt3/2$. The remaining edges have
angle $2\pi/3$.

Partition the circle of determinant arguments into eight equal
half-open arcs, giving opposite arcs the same colour. Arguments
within one arc differ by at most $\pi/4$, and any circular
distance across opposite arcs is at least $3\pi/4$. This proves
the four-colour assertion. With $m=1$ edges removed use nine
equal arcs, colouring their indices modulo three. Then arguments
of the same colour have circular distance at most $2\pi/9$ or
at least $4\pi/9$, as required.

On a closed walk of at most five remaining edges the signed sum of
angles is zero, since its absolute value is less than $10/\sqrt3<2\pi$.
Three positive terms outweigh any two negative ones, and two
outweigh one. This rules out three- and five-cycles and proves
the four-cycle assertion.

## A pentagon

Take the five-cycle metric with adjacent distance $144/109$ and
nonadjacent distance $288/109$. It is a rational weighted Hamming
metric. Use the five cuts separating a consecutive pair from its
complement, each of weight $72/109$. Both distance values occur
individually for ternary Hadamard matrices, by $p=9,q=3$ in the
[quartet construction](exact-lift.md) and by addition. Every
three-point submetric with two short edges is realized by two
independent copies of that construction.

The five short edges would give a five-cycle using no
single-rectangle unit edge. Thus the pentagon cannot be realized.

## Triangles and a unique third point

Direct a pair at positive distance less than $4n/3$ towards the
matrix obtained by multiplying changed entries by $\omega$, using
the [common-multiplier theorem](second-distance.md). In a triangle
of such edges a transitive orientation is impossible. At each
position on the directed path of length two there can be at most
one change since two changes multiply by $\omega^2$.
The third distance would therefore be the sum of the first two,
at least $2n$.

In the resulting directed cycle each position changes zero or
three times. The matrices are $A+\rho H$ for $\rho=1,\omega,\omega^2$
with $A,H$ disjointly supported. The three Gram identities yield
$AH^*=A^*H=0$ and $AA^*+HH^*=nI$. Thus $HH^*/n$ is a projection
and the common distance is $n\operatorname{rank}H$. It must be
$n$ and $H$ has rank one. Its support is a single rectangle.
In particular no four vertices can be pairwise at positive distance
less than $4n/3$, since every tournament on four vertices contains
a transitive triple.
Two vertices on a short triangle determine its third vertex
uniquely, since the common support and the missing root at each
of its entries are determined. In particular the unit edges among
all neighbours at distance one from a centre form a matching.

These graph constraints use fixed labels. For an exact rational
test involving a whole configuration see the
[finite templates](short-connected.md) and the
[unit sphere](minimum-spheres.md).
