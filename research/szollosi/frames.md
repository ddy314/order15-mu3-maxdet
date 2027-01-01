# Selecting an orthogonal basis at the odd part of the order

Let $n=2m$ with $m$ odd, $z=e^{\pi i/3}$, $E=\mathbb Z[z]$.
A flat column has entries in $\mu_6$. A line of flat columns
identifies its six unit multiples. We allow any previously
specified orthogonal flat columns $P$ of length $n$, including
none. Put $h=n-\#\{\text{columns of }P\}$.

There is a way to **eliminate the choice of a code at two**
from the [module construction](completion.md). At 134 one chooses
only an ordinary linear subspace $U\subseteq\mathbb F_{67}^{134}$.
The lines to consider are the flat $x$ with

$$
P^*x=0,\qquad x_+\in U,\qquad x_-\in U^\perp, \tag{1}
$$

where $+$ and $-$ send $z$ to 30 and 38 modulo 67. Impose the
two residue conditions on $P$ as well. There is no condition
modulo two in this list.

**Selection theorem.** For fixed $U$, one can count and construct
all completions from the list (1). Once the list is given, the
decision and count take polynomially many operations in $n$ and
the list size. Apart from independent problems of dimension at
most eight, selection amounts to pairing two sets of the same
size in every part of a partition. A part with $a$ objects on
each side contributes $a!$ or $3^a a!$ to the count.

**Changes of columns.** Any two completions for the same $U$ are
connected by changes of at most eight new columns at a time,
through completions for the same $U$. In the parts of dimension
greater than eight, four columns at a time suffice. We count up
to permutations and unit scalings of the new columns.

The cost statement concerns selection **after** obtaining the
individual lines. It does not bound the work of finding a
successful subspace. We give the proof for every odd $m$.

## 1. The fixed module and its short vectors

Take a submodule $B=B^\perp$ in $(E/mE)^n$ for the Hermitian
pairing, containing the reductions of $P$. When $m=67$ this
is exactly $U$ on the first factor and $U^\perp$ on the second,
since conjugation interchanges them. Define

$$
M=\{x\in E^n:x\bmod m\in B,\ P^*x=0\},\qquad
(x,y)=x^*y/m.
$$

This positive definite Hermitian lattice is integral and of
rank $h$ over $E$. Indeed $P^*x=0$ has a basis of solutions
over the fraction field, which can be scaled into $mE^n$.
A vector of squared length one will be called a unit vector and
one of squared length two a root. We identify their lines up to
unit scalars as well. All vectors on one complex line of the same
one of these lengths differ by a unit. For roots this follows
since their pairing must have norm four and the only such elements
are twice units.

The goal is exactly an orthogonal basis of $h$ flat root lines
of $M$, meaning a basis of its complex span. A root is flat if
and only if it has **no zero entry**, since its ordinary squared
length is $2m=n$. Alternatively it suffices that every coordinate
be nonzero modulo $1-z^2$.

Every full matrix $H$ determines a unique $B$. Indeed its columns
span an isotropic module modulo $m$. If $H^*x=my$ over $E$,
then $2x=Hy$ since $HH^*=2mI$. Since 2 is invertible modulo $m$,
the span is self-dual. Thus counts from distinct $B$ do not
overlap.

## 2. How to obtain all the necessary short vectors

One may work with all unit vectors and roots of $M$. Here is a
second procedure using only the given list of flat lines.

If a flat orthogonal basis $f_1,\ldots,f_h$ exists, every
$x\in M$ has the expression

$$
x=\frac12\sum_i a_i f_i,\qquad
a_i=(f_i,x)\in E,\qquad \sum_i N(a_i)=2(x,x). \tag{2}
$$

Thus to get all unit vectors and roots it suffices to use up to
four distinct entries of the list in place of the $f_i$, with
the nonzero coefficients having total norm two or four.
Retain just results in $M$ of squared length one or two.
This uses polynomially many trials since the allowed coefficients
form a fixed finite set. Include the original flat lines.

If a basis exists this recovers every short vector needed below.
If it does not, an incomplete list can never give a false success,
since the output bases use only mutually orthogonal lines of the
original list. In particular a failure of any necessary structure
test below can return zero immediately.

## 3. All unit directions can be dealt with at once

Distinct unit lines are orthogonal by integrality. Choose a
representative $u_i$ of each. A root not perpendicular to some
$u_i$ has a unit for that coefficient by Cauchy–Schwarz and
the absence of norm two in $E$. Subtracting the projection gives
another unit vector. So these roots are precisely

$$
u_i+\epsilon u_j,\qquad i\ne j,\quad\epsilon\in\mu_6
$$

up to scaling. Two roots with just one index in common cannot
be orthogonal. For the same two indices they are orthogonal
exactly for opposite values of $\epsilon$.

Consequently any basis on these axes must pair them, using both
opposite roots of each pair. The two are flat exactly when the
coordinates of $u_i,u_j$ have disjoint supports covering all
positions and are units on their supports. Indeed the sum of
the two squared moduli in each position is twice the sum of the
two original squared moduli. This gives the test since the
latter are nonnegative integers.

Group the unit axes by their supports, necessarily of size $m$.
Every class must have as many members as its complementary class.
With $a$ of each there are $a!$ pairings and three independent
phase choices per pair, giving $3^a a!$.

For example let $K$ be any $BH(m,6)$ and use the module of

$$
\begin{pmatrix}K&K\\K&-K\end{pmatrix}
$$

with no prescribed columns. The columns of $K$ in the top and
bottom halves separately are unit vectors in $M$, by taking
half sums and half differences and using oddness of $m$.
They account for all $2m$ directions. There are exactly
$3^m m!$ matrices for this same odd part, with labeled rows and
the stated column convention. This works for all $m=3^j$ by
tensoring the Fourier matrix of order three.

### An example with eleven distinct partitions

Take the order-22 matrix $H$ printed in [the matching
construction](pairs.md), with no prescribed columns. For each
pair of columns $x,y$ in the following order, their coordinate
ratios are signs. Multiply the ratio vector by its entry in
row zero. On rows $2,6,8,12,14$ the resulting signs, with a bit
one meaning negative, are as follows. Indices start at zero.

~~~
0,1   2,4   3,5   6,18  7,19  8,20  9,21  10,14 11,15 12,16 13,17
00001 01101 00010 01011 01010 01100 01110 10100 11100 10011 10111
~~~

The half sums and half differences are integral and belong to
the lattice for the module generated by $H$ modulo 11. They
are 22 orthogonal unit vectors. The table distinguishes all
eleven support partitions, so here the count is exactly
$3^{11}=177147$. This counts column sets for the fixed module,
with no quotient by row operations.

## 4. The part perpendicular to all unit vectors

Join two distinct remaining root lines when they are not
orthogonal. The connected components have mutually orthogonal
spans. Together with the unit directions they must span
dimension $h$, and each component must have a flat orthogonal
basis of its own span. Counts multiply.

For a component of dimension $r\le8$ count all $r$-subsets of
its flat lines that are mutually orthogonal. This is a bounded
dimension test. In fact for distinct root lines in this part,
the pairing has norm zero or one. Norm three would, after
a unit scaling, give real part $3/2$, making the difference
a unit vector. Thus unit-length normalizations of distinct
root representatives have mutual distances at least one.
Disjoint balls of radius $1/2$ in a ball of radius $3/2$ give
at most $3^{2r}$ lines.

For $r>8$ the [four-coordinate proof](tetrads.md) gives the
following necessary description whenever a basis exists. In
some orthonormal coordinates $e_1,\ldots,e_r$ all root lines
of this component are precisely

$$
e_i+e_j,\quad e_i-e_j\qquad(1\le i<j\le r). \tag{3}
$$

The $e_i$ here need not themselves belong to $M$.

One can read the pairs in (3) directly from the graph. The two
lines for the same support have identical open neighborhoods.
Different supports have different neighborhoods, since edges
of the complete graph on $r$ vertices with different endpoints
can be distinguished by another edge meeting just one of them.
Contract equal-neighborhood pairs. The resulting vertices
represent the edges of the complete graph, adjacent exactly
when they share an endpoint. To recover its stars, take triples
of pairwise adjacent vertices with a common neighbor outside
the triple, adjoining all their common neighbors. Indeed three
mutually incident edges either form a triangle, with no such
neighbor, or share an endpoint. This recovers the $r$ stars
and labels every support by two indices. Check all these
incidences against (3).

Keep the edge $ij$ only if **both** lines of that support are
flat. An orthogonal basis is exactly a perfect matching of this
graph of retained edges, using both lines on each chosen edge.

### Why only balanced pairs of classes remain

In (3) we have $w_i=2e_i\in M$ by adding two roots. Form the
coordinate profile $b_i=(|(w_i)_l|^2)_{l=1}^n$. The two roots
on $ij$ are flat if and only if

$$
b_i+b_j=4\mathbf1. \tag{4}
$$

Indeed the squared moduli of the two entries of the roots in
each position sum to $(b_i+b_j)_l/2$. If that sum is two, each
must be one, since two is not an Eisenstein norm. No profile is
its own complement for the same reason.

Thus the retained graph has to be a disjoint union of complete
bipartite graphs with equally large sides, with no isolated
vertices. Check this directly on the retained edges, without
constructing the coordinates $e_i$. Each part with $a$ vertices
on either side contributes $a!$. Conversely any such matchings
give actual orthogonal bases by the checked graph and flatness
conditions. This proves the counting and construction claims.

## 5. Moving between solutions

In a balanced complete bipartite graph, any two pairings are
connected by transpositions of partners. Each transposition
replaces four columns. Changing a phase choice in Section 3
uses two columns. A component of dimension at most eight can
be replaced in full. All other columns stay fixed. This proves
the assertion about changes of columns.

For two full matrices $H,H'$ the condition that they use the
same odd part is exactly

$$
H^*H'\equiv0\pmod m,
$$

by self-duality and Section 1. Thus the conclusion about moves
can also be applied without first describing either module.

At the opposite extreme from Section 3, suppose the kernel
of $H$ over $\mathbb F_4$ has minimum weight at least six.
Then the only root lines for its odd part are the original
columns. Indeed (2) with $P$ empty implies $Ha=0\bmod2$,
while $\sum N(a_i)=4$ for a root. Hence every $a_i$ is even,
leaving just twice a unit in a single position. This gives
uniqueness using only the odd part.
