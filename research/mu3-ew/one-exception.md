# Changing one corner to recover the orthogonal directions

**Theorem.** Let $H$ have order 51 over $\mu_3$ and $Q\le375$.
If either the row or column colours are mixed, then $Q=375$ and on
at least one side the ordinary vertices form a matching of 25 unit
edges, with every exceptional link of squared modulus 3. In particular
$|\det H|^2\le48^{25}54^{24}\cdot2604$, attained by the paper's
weighing-matrix construction.

By the [two-exception argument](two-exceptions.md), each side has
one exceptional index. Use $T,S$ for the ordinary Gram perturbations
divided by three, $R,C$ for the ordinary isolates, $r,s$ for their
counts, and $u=50-r$, $v=50-s$ for the active counts. Both graphs
are nonempty and each has total weight at most 25. Interchanging the
two sides by adjunction we may assume $u\ge v$.

## 1. The replacement

First suppose $r>0$. Scale rows and columns so that the exceptional
row and column are ones. With the exceptional indices last write

$$
H=\begin{pmatrix}B&{\bf1}\\{\bf1}^T&1\end{pmatrix},
\quad G=HH^*,\quad K=H^*H,\quad r_i=G_{i,51},\quad c_j=K_{51,j}.
$$

On $R\times C$ the identity $GH=HK$ gives $r_i=c_j$. Call this
common value $z$. Replace the corner 1 by $1-\bar z$ and call the
result $X$. It is useful to allow this entry to leave the alphabet.
Every isolate is now fully orthogonal to the other rows or columns.

$$
XX^*=51I+3M,\qquad
M=\begin{pmatrix}T&a\\a^*&\tau\end{pmatrix},\qquad
a_i=(r_i-z)/3,\quad \tau=(|z|^2-2\operatorname{Re}z)/3 .
$$

All entries of $M$ are Eisenstein integers. In fact the ordinary
exceptional links are congruent modulo 3 by the colour rule, and
$3\mid |z|^2$, $3\mid 2\operatorname{Re}z$ since $1-\omega$ divides $z$.
Write $Y=X_{*,C}=H_{*,C}$. Then $MY=0$, since $X^*X$ has columns
$51e_j$ on $C$. The projection $P=I-YY^*/51$ has constant diagonal
$p=(v+1)/51$ and contains the image of $M$ in its range.
In particular, with $h=51$ and $\mu=B_{*,C}{\bf1}/s$,

$$
a=-T\mu,\qquad \tau=\mu^*T\mu,\qquad
\|\mu\|^2=p/(1-p),\qquad
2\le\operatorname{rank}T=\operatorname{rank}M\le p(u+1). \tag{1}
$$

The squared norm follows by averaging the orthogonal columns of $Y$
and dropping their last entry. The rank bound uses the support of $M$
and the projection test from [§1](two-exceptions.md). Every nonzero
vector in its image has support at least $1/p$. Also, for
$w_i=\sum_j|T_{ij}|^2$,

$$ |a_i|^2\le w_i p/(1-p). \tag{2} $$

## 2. Leaves and cycles

Let $f$ count the distinct neighbours of leaves in $T$.
Their rows of $Y$ are constant, by the corresponding equations of
$MY=0$ and the last row of ones. Thus $(f+1)s\le51$.
If there is a leaf, then $s\le25$ and $f\ge u-25=25-r$ by
counting tree components. For $3\le r\le23$ this would require
$(26-r)r\le51$, impossible. At $r=2$ the total excess of twice
the edge count over the active vertex count is at most two.
Components larger than single edges use at most six vertices, since a
connected graph on $b\ge3$ vertices has $2e-b\ge b/3$ for $e$ edges.
Thus $f\ge42$, impossible. At $r=24,25$ we have $f\le1$ and hence
at least $u-1\ge24$ edges. Every exceptional link has squared modulus
at most 12 by the budget. A leaf neighbour is constant on at least
24 columns, forcing its exceptional inner product to have modulus
at least $(72-51)/2$, again impossible.

At $r=1$ there are exactly 25 unit edges, forming a path on three
vertices and 23 isolated pairs. Thus $f=47$ and $s=1$, giving the
same graph on the other side. Each of $G-51I,K-51I$ has a
one-dimensional kernel supported on at most three coordinates.
Indeed the ordinary isolate forces the exceptional coordinate to
vanish. The ordinary kernel is spanned by the isolate and a vector
on the two path ends. The remaining equation is nonzero on the
isolate. Now $H$ carries the column kernel into the row kernel,
multiplying norms by $\sqrt{51}$. A matrix of unit entries restricted
to three rows and three columns has norm at most 3, a contradiction.

Consequently the row graph has minimum active degree at least two,
so $u\le25$. If $v=25$ then $u=v=25$, all active vertices have
degree two with unit edges and all exceptional links are minimal.
No two rows of $Y$ are proportional, since agreement after rephasing
on 25 places would force inner product modulus at least 12. For each
active vertex the two neighbouring rows of $Y$ therefore have a
nonzero constant linear combination with unit coefficients, by $MY=0$.
Two complex numbers of modulus one with fixed nonzero sum are fixed
as an unordered pair. Hence each neighbour row takes two values, and
the two induce the same partition of $C$ into level sets. For one
partition there are only two such ternary rows up to phase.
Moving by two steps around an odd cycle visits the entire cycle,
forcing at least three rows for the same partition. Since the active
order 25 is odd, this is impossible.

## 3. A single short relation controls the support

We now have $v\le24$ and put $k=\lceil 1/p\rceil\ge3$.
Every active vertex has degree at least $k-1$ and hence weight
at least $k-1$. A row of weight $k-1$ uses $k-1$ unit neighbours
and has $a_i\ne0$. All such rows share **one** neighbourhood $D$.

Indeed two distinct intersecting neighbourhoods would give independent
relations on at most $2(k-1)$ coordinates, including $h$. Their
projection trace is strictly below two. Disjoint neighbourhoods would
each consume at least $1/(k-1)$ of $\|\mu\|^2$, by $a=-T\mu$ and
$|a_i|\ge1$. But $p<1/(k-1)$ implies
$p/(1-p)<1/(k-2)\le2/(k-1)$.

If there are $b$ rows of weight $k-1$, the $k-1$ vertices of $D$
are outside this set and each meets them all. Therefore, also when
$b=0$,

$$
50\ge\sum_i w_i\ge ku-b+(k-1)\max(0,b-k)\ge k(u-1). \tag{3}
$$

Together with (1) this gives $u\ge10$ and $k\le5$.

### Rank at most three

For $k\ge4$ we have $u\le13$, so (1) gives rank at most three.
The active graph is complete multipartite by the rank argument in
[§2](two-exceptions.md). For $k=4$ one has $u\ge v\ge12$ and minimum
degree three, requiring at least $3(u-3)>25$ edges.
For $k=5$ we have $10\le u\le11$ and minimum degree four.
This leaves $u=v=10$. The only partitions with parts at most six and
at most 25 cross pairs are $(4,6)$ and $(5,5)$, since a third part
requires at least as many pairs as $(6,3,1)$. All edges are units
since a nonunit would add at least two to the weight.
The rank is two by (1), so $T$ factors as $fg^*+gf^*$ with $f,g$
supported on the two parts and unit on those supports. Indeed the
off-diagonal block has rank one and unit entries.

Write $a=\alpha f+\beta g$. By (1),
$\alpha=-g^*\mu$, $\beta=-f^*\mu$. The two coefficients are Eisenstein
integers, and

$$
|\alpha|^2/\|g\|^2+|\beta|^2/\|f\|^2\le 11/40 .
$$

At most one is nonzero, and that one is a unit. Thus $\tau=0$.
Now $1-\bar z$ has modulus one and is 1 modulo $1-\omega$, so it
is a third root. Consequently $X$ is ternary. The nonzero eigenvalues
of $M$ are $\pm\sqrt m$ where $24\le m\le31$ by the trace of its
square. But $|\det X|^2=3^{51}17^{49}(17^2-m)$ has odd valuation at 17.

### Three coordinates

It remains to consider $k=3$, so $16\le v\le u\le17$.
If $v=16$, then $p=1/3$ and there is no relation on three coordinates.
Indeed its line would exhaust the full trace of $P$ on the three
coordinates. The compression would then be a projection, with zero
cross block to the complement since $P^2=P$. Thus rows of $Y$ in
those positions would be orthogonal to rows outside them, impossible
for ternary rows of length $s=34$.

Still assuming $v=16$, the minimum active degree is at least three, so $u=16$.
All edges are units since a nonunit would spend four extra degree
units above the minimum total 48. At least 14 rows have degree
three. On all these rows $a_i\ne0$ by the same relation test.
But $\|T\|_{\rm op}^2\le17$, since the absolute row sums of $T^2$
are at most the sum of the degrees of the neighbours, bounded by
$3\cdot5+2$. Thus $\|a\|^2\le17/2$ by (1), a contradiction.

Suppose $u=v=17$. There must be $b\ge1$ rows of weight two.
By (3) they all meet the same pair $D$. Every weight $w_i$ is at
most five. For a vertex of $D$, the other endpoint has weight at
least $\max(3,b)$, leaving at most
$50-2b-3(15-b)-\max(3,b)\le5$ for the given vertex.
Outside $D$ and the $b$ rows, the analogous bound is
$50-2b-3(14-b)-2\max(3,b)\le5$. Thus by (2) every ordinary column
of $M$ has squared norm at most seven, since $p/(1-p)=6/11$.
All its nonzero entries are units, because the bound
$|M_{ij}|^2\le7p<3$ excludes nonunits.

**Proportional triples.** Let $w$ be any column with exactly three
units on a set $L$ and zeros elsewhere. Subtract the projection
$ww^*/3$ from $P$. The remaining projection has trace $3p-1=1/17$
on $L$. Thus any ordinary column $x$ of $M$ satisfies

$$
\left\|x_L-\frac{w^*x}{3}w_L\right\|^2\le\|x\|^2/17\le7/17.
$$

Indeed the squared operator norm of restriction from the remaining
subspace is at most this trace. After undoing the three unit phases
the left side is one third of the sum of squared pairwise differences
among three Eisenstein integers. Unless they coincide this is at least
$2/3$. Thus all ordinary columns restrict to multiples of $w$.
The same holds for the last column, since the ordinary columns already
span the image by (1).

Apply this to $L=D\cup\{h\}$ using a weight-two row of $T$.
The three rows of $M$ on $L$ are proportional by units. The zero
diagonal on $D$ forces $M_{L,L}=0$, so $\tau=0$ and $X$ is ternary
as before. These three vertices have common degree $d$ between three
and five, and $\|a\|^2=d$. The entire active graph of $M$ has
18 vertices, all edges unit, and minimum degree three. Its total
degree above three is at most $50+2d-54=2d-4$. The triple $L$
alone spends $3(d-3)$, leaving at most $5-d$ elsewhere.

Every neighbour of a degree-three vertex belongs to a triple of
proportional rows by the same argument. In particular a vertex of
degree above three outside $L$ could not meet any degree-three vertex.
Indeed it would then have two other vertices of the same degree
in its triple. If this triple intersected $L$ it would equal $L$,
since the projection trace on five coordinates is less than two.
Outside $L$ there is room for at most two such vertices.
For $d=3$ this leaves too few possible neighbours. For $d\ge4$
there is room for at most one such vertex outside $L$, with only
the three members of $L$ as possible neighbours. Therefore every
vertex outside $L$ has degree three.

The component on $L$ is consequently a complete bipartite graph
with parts of size 3 and $d$. All other components are complete
three-by-three bipartite graphs, since the three neighbours of a
vertex have identical neighbourhoods. Thus $18-3-d$ is divisible
by six, forcing $d=3$. The three components each have rank two
by proportionality, with nonzero eigenvalues $3,-3$. This gives

$$ |\det X|^2=3^{51}17^{45}(17^2-9)^3, $$

again impossible. This finishes the case in which both sides have
ordinary isolates.

## 4. Covering the ordinary vertices

We must have $r=0$. The 25-edge budget now forces a perfect matching
of unit edges and all exceptional links minimal, giving $Q=375$.
The ordinary Gram block $D=51I+3T$ has eigenvalues 48 and 54, each
with multiplicity 25. The exceptional link vector $g$ has squared
norm 150, so taking the Schur complement gives

$$
|\det H|^2
=48^{25}54^{25}(51-g^*D^{-1}g)
\le48^{25}54^{25}(51-150/54)
=48^{25}54^{24}\cdot2604 .
$$

This proves the theorem. The [companion rigidity argument](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/research/gram-stability/research/gram-stability/rigidity.md)
also forces the opposite matching and the phases. That stronger
statement is independent of the bound above. A larger determinant
at higher $Q$ is not ruled out by this theorem.
