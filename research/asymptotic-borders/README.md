# Ternary determinants approaching the Hadamard bound at obstructed orders

At orders divisible by three, two ternary rows can be orthogonal even
when a full orthogonal basis is impossible. Does this obstruction cost
a fixed positive fraction of the Hadamard bound uniformly over all
such orders? The answer is **no**.
We give an unconditional construction with ratios tending to one.
The final corollary places such an order just above every sufficiently
large real number, up to a relative error tending to zero.

Let $\omega=\exp(2\pi\mathrm i/3)$ and $\mu_3=\{1,\omega,\omega^2\}$.
Write $D_3(n)$ for the largest absolute determinant of an order-$n$
matrix over $\mu_3$, and put

$$
Q(H)=\sum_{i<j}|(HH^*)_{ij}|^2
=\tfrac12\|HH^*-nI\|_F^2 .
$$

**Theorem.** Let $t$ be a positive integer, $m=3^{3t+3}$,
$q=4^s$ with $s$ a positive integer, and $n=m(q+1)$. No $BH(n,3)$
exists, but there is a ternary matrix $H$ with

$$
\frac{Q(H)}{n^2}=
\frac{9q(q-1)}{(q+1)^2}\,3^{1-2t}
+O\left(\frac{27^t}{q+1}\right).
$$

For the least power of four $q\ge3^{5t}$ this gives
$Q(H)=O(n^{7/4})$ and

$$
1-\frac{|\det H|}{n^{n/2}}=O(n^{-1/4}).
$$

In particular the limsup of $D_3(n)/n^{n/2}$ over multiples of three
without a $BH(n,3)$ is one.

Indeed $n$ is odd, and $q+1\equiv2\pmod3$ has a prime factor
$p\equiv2\pmod3$ of odd multiplicity. It occurs to odd multiplicity
in $n^n$ as well. Such a prime divides $a^2-ab+b^2$ only when it
divides both $a,b$, since otherwise there would be a nontrivial cube
root of unity modulo $p$. Its exponent in every nonzero Eisenstein
norm is therefore even. A ternary determinant cannot have squared
modulus $n^n$.

## Why split a Fourier matrix?

Preserving a complete orthogonal core and adding a fixed border already
costs a constant in the [fixed-core calculation](fixed-core.md).
The [repository paper, §§2 and 4](../../paper/paper.tex) instead gives
excellent ratios when certain balanced weighing matrices exist.
We avoid assuming an infinite supply of those designs. This is the
third-root setting, distinct from the two real sign questions in
[Problem 7 of the survey](https://arxiv.org/pdf/2610.27175v3#page=11).

Start with a symmetric matrix $C$ having zero diagonal, third roots
off the diagonal and $CC^*=qI$. Simply filling the holes couples each
new block to all the old ones. We use **both** $C$ and $\overline C$
on disjoint parts $A_0,A_1$ of a Fourier matrix and fill the diagonal
with $D$. The coefficient of $C$ in the Gram error is now

$$\mathcal X=A_0D^*+DA_1^*.$$

We construct $D$ in two Fourier bases. In these bases we can
make the cross term vanish on every entry joining opposite colours.
We begin with a graph whose neighbourhoods are affine lines. We
exchange parts of the endpoints to get a forest with an isolated
loop. On many copies of this graph the Fourier coefficients are
chosen jointly, so that only the tiny loop contributes to the
cross term. The absence of four-cycles controls a fourth moment
which bounds the remaining energy.

## 1. A matching and five paths

Let $a,b,e$ be a basis of $\mathbb F_3^3$. In the following construction $u$ ranges over
$\{a,-a\}$ and $v$ over $\{b,-b\}$ independently.

Start with the plane spanned by $a,b$, together with the six points
$\pm e$, $u-e$ and $v+e$. Make the following undirected joins.

* Give zero a loop and join it to $e$ and $-e$.
* Join $u$ to $e,-u,u-e$ and join $v$ to $-e,-v,v+e$.
* Join $u+v$ to $-u-v,u-e,v+e$.

Repeated specifications of the same edge count once. These fifteen
vertices form a set $S_0$. The neighbourhoods at $0,e,-e$ are the
three coordinate lines through zero. Those prescribed at $u,v,u+v$
each consist of three distinct points summing to zero. At $u-e$ the
neighbourhood is $u+\langle b\rangle$, and at $v+e$ it is
$v+\langle a\rangle$. Thus every neighbourhood $N(i)$ is an affine
line.

In the two lists below
digits are the **original** coordinates in the basis $a,b,e$.
Mark one edge incident to each vertex, counting the loop once,
using the matching

$$
\begin{array}{cccc}
000-000&001-100&002-020&200-202\\
102-110&010-011&220-021&120-210 .
\end{array}
$$

Separately partition the vertices into five paths of length two.
In each of the following triples the first vertex is the centre
and the other two are the leaves.

$$
(000,001,002),\quad(100,102,200),\quad(020,021,010),\quad
(210,011,120),\quad(220,202,110).
$$

Both lists can be checked directly against the joins above.
Call the ten edges from these centres to their leaves the path edges.
On a directed edge define four real weights.

| Weight | Rule |
|---|---|
| $L$ | One on marked edges, zero otherwise |
| $X$ | $-1/3$ on marked edges, $2/3$ otherwise |
| $Y$ | $-1/2$ on path edges, one otherwise |
| $Z$ | One from centre to leaf on a path, minus one in reverse, zero otherwise |

Off the graph all weights are zero. Write $\delta=\omega-\omega^2$.
On $t$ directed edges use the joint coefficient

$$
\frac{\delta}{3}\left(\prod_{j<t} X_j\right)Y_t
+\frac12\left(\prod_{j<t} L_j\right) Z_t . \tag{1}
$$

Reversal takes this to its negative conjugate. At the tuple of
loops $Y_t=1$, $Z_t=0$, and the squared modulus is $3^{1-2t}$.
On every tuple of edges the imaginary part is nonzero.

## 2. The Fourier sum

Fix the initial vertex in each coordinate. In the first $t-1$
neighbourhoods give the marked neighbour parameter zero, with
the other two at $\pm1$. In the final neighbourhood, at a path
centre give the unique non-path neighbour parameter zero, and at
a leaf give its centre parameter zero. These parametrizations are
affine since every permutation of three points is affine over
$\mathbb F_3$.

Summing against a linear Fourier phase in any of the first $t-1$ parameters takes
$L$ to one and $X$ to one or minus one. Indeed the three values
of $X$ are $(-1,2,2)/3$. Denote the product of these Fourier signs
by $\sigma$. The last line then has coefficients
$\sigma\delta Y/3+Z/2$. Applying its Fourier phase gives the table

| Vertex at the last digit | Frequency zero | Nonzero frequency |
|---|---|---|
| Centre | $1$ | $(-1+\sigma\delta)/2$ |
| Leaf | $(-1+\sigma\delta)/2$ | $(-1-\sigma\delta)/2$ |

For example at a centre the final three $Y$ weights are
$(1,-1/2,-1/2)$ and the $Z$ weights are $(0,1,1)$. At a leaf
they are $(-1/2,1,1)$ and $(-1,0,0)$. Thus every Fourier sum is a
third root. Affine constants in the phases merely multiply it by
another third root.

## 3. The graph after exchanging column coordinates

For a vertex $i=xa+yb+ze$ write

$$
p(i)=(x-z,y-z),\qquad h(i)=z .
$$

The combined map is linear and bijective on $\mathbb F_3^3$. On the
27 points $(p,h)$ of the resulting grid replace each directed edge
$i\to j$ by

$$
(p(i),h(j))\to(p(j),h(i)),
$$

carrying its weight to the new edge. Both endpoints together
recover $i,j$, so there is no collision. This is the partial transpose
in the second coordinate of the weighted adjacency matrix extended
by zeros. Reversal still corresponds to transposition. Denote the
resulting graph by $G$.

Here is its entire support, listing undirected edges only. For brevity
a string denotes the digits $h,p_1,p_2$ in that order, and a star
ranges over the three digits.

| Vertex | Neighbours to join |
|---|---|
| $000$ | $000$ |
| $001$ | $002,\ 22{*}$ |
| $020$ | $010,\ 1{*}1$ |
| $011$ | $022,\ 20{*}$ |
| $022$ | $1{*}0$ |
| $021$ | $012,\ 21{*},\ 1{*}2$ |

The table follows by substituting the three types of joins of §1
in the displayed formula. In particular $000$ is an isolated loop
and every other component is a tree. The degrees, counting the loop
once, consist of one 7, four 4s and twenty-two 1s.

The letters $L,X,Y,Z$ will also denote their weighted matrices on
$G$. For $t$ digits the coefficient matrix after each digit has
undergone this exchange is

$$
M_t=\frac{\delta}{3} X^{\otimes(t-1)}\otimes Y
   +\frac12 L^{\otimes(t-1)}\otimes Z.
$$

It is skew-Hermitian and $\|M_t\|_F^2=15^t$. Indeed the exchange
preserves the squared Frobenius norm, and before the exchange each
of the $15^t$ rows has squared norm one by the preceding Fourier
calculation and Parseval.

For a real symmetric matrix $B$ on $G$,

$$
\operatorname{tr}(B^4)
=2\sum_i\left(\sum_j B_{ij}^2\right)^2-\sum_{i,j} B_{ij}^4 ,
$$

since distinct vertices have at most one common neighbour. In
**packed** coordinates $(z,x-z,y-z)$ the marked degrees are as follows,
by direct substitution in the matching.

| Packed vertex | Degree | Marked degree |
|---|---:|---:|
| $001,020,011,022$ (each) | 4 | 1 |
| $021$ | 7 | 3 |

The other 22 vertices have degree one, eight marked and fourteen
unmarked, since there are 15 marked incidences. It follows that

$$
\begin{aligned}
\operatorname{tr}(L^4)&=2(4+9+8)-15=27,\\
\operatorname{tr}(X^4)&=
\frac{2(4\cdot13^2+19^2+8+14\cdot16)-(15+30\cdot16)}{81}
=\frac{2043}{81}<27 .
\end{aligned}
$$

The squared Frobenius norm of $M_t M_t^*$ is therefore $O(27^t)$.
Indeed for either summand $B$ of $M_t$, $\|BB^*\|_F^2=O(27^t)$
by multiplication of fourth moments under tensor products. For the
two mixed terms use
$\|BC^*\|_F^2\le\|B^*B\|_F\|C^*C\|_F$ by Cauchy–Schwarz.

## 4. The two Fourier spaces and the exceptional cells

Apply $p,h$ coordinatewise on $S=S_0^t$. Use spaces

$$
A=\mathbb F_3\oplus(\mathbb F_3^2)^t,\quad
B=\mathbb F_3^t,\qquad
I=A\oplus\mathbb F_3,\quad J=B\oplus\mathbb F_3.
$$

Thus $|I||J|=m$. The extra first coordinate of $A$ will allow a free
choice of colours when pairing ordinary cells. For $s\in S$ write
$a_s=(0,p(s))\in A$ and $b_s=h(s)\in B$. Call the $15^t$ cells
$(a_s,b_s)$ in $A\times B$ exceptional.

Use normalized Fourier matrices $(F_E)_{uv}=|E|^{-1/2}\omega^{u\cdot v}$
for $E=I,J$ and set

$$
U=I_{|I|}\otimes F_J,\qquad V=F_I\otimes I_{|J|}.
$$

Write the row of a matrix $K$ as $(i,y)$ and its column as $(k,z)$,
where $i,k\in I$ and $y,z\in J$. Its outer cell is $(a,b)$ if
$i=(a,x)$ and $z=(b,z_0)$. For $D=\sqrt m\,UKV^*$ the entry at
$(i,\xi),(\eta,z)$ is

$$
\sum_{y,k} K_{(i,y),(k,z)}\omega^{\xi\cdot y-k\cdot\eta}.
$$

In particular it uses just one outer cell.

Set $K=W+R$, where $R$ uses just the exceptional cells and $W$
uses the others. In all descriptions unspecified entries are zero.
For $s,t'\in S$ with $t'_j\in N(s_j)$ for every $j$, and
$x,z_0\in\mathbb F_3$, set

$$
R_{((a_s,x),(b_{t'},z_0)),\,((a_{t'},x),(b_s,z_0))}
=\frac{\delta}{3}\left(\prod_{j<t}X_j\right)Y_t
+\frac12\left(\prod_{j<t}L_j\right)Z_t,
$$

using the edges $s_j\to t'_j$ in (1). After dropping the zero
rows and columns from the extra first coordinate this is nine
copies of $M_t$. In particular $R$ is skew-Hermitian and

$$
\|R\|_F^2=9\cdot15^t,\qquad \|RR^*\|_F^2=O(27^t).
$$

In an exceptional outer cell the Fourier phase is affine in the
line parameters in §2 because $p,h$ are linear. Thus that section
gives ternary entries of $D$ in these cells.

## 5. Completing the ordinary cells

Assign a colour to every grid point $(a,b)$ with first coordinate
of $a$ zero. These are the vertices of the support of $M_t$.
Use a bipartite colouring of each non-loop tree of $G$ and read
the colour from the first coordinate not equal to $000$ in the tensor
tuple. For the all-zero tuple choose colour zero. This rule colours
the two endpoints of every edge oppositely except the unique loop,
since a coordinate equal to $000$ stays there and every other edge
stays away from $000$.

For each $b\in B$, pair the ordinary cells in its column so that
each pair has opposite colours. This is always possible. In one
coordinate the three fibres of $h$ on $S_0$ have sizes $9,3,3$.
Hence the number of exceptional cells in each column is odd, and the
number of ordinary cells is even. Each already coloured ordinary
cell can be paired with a fresh cell of nonzero first coordinate,
as there are twice as many fresh cells as all initially coloured
cells. Pair the remaining fresh cells arbitrarily and assign opposite
colours within each pair. Let $P$ be the diagonal projection onto
colour one, using the colour of $(a,b)$ at each index $((a,x),(b,z_0))$.

For a pair $(a,b),(c,b)$ choose its first member. In this outer cell
put, for all $x,z_0,u\in\mathbb F_3$,

$$
W_{((a,x),(b,x+u)),\,((c,z_0+u),(b,z_0))}
=\frac{\mathrm i}{\sqrt3}
\omega^{-u^2+xu+(z_0-x)^2}.
$$

Use the negative adjoint for the other member. In the Fourier sum
for this orientation the old $z_0+u$ and $x+u$ are fixed.
Substituting $x=(x+u)-u$ and negating the exponent gives quadratic
coefficient $2=-1$ again. Both orientations therefore yield ternary
entries of $D$ by the line Gauss sum

$$
\frac{\mathrm i}{\sqrt3}\sum_{u\in\mathbb F_3}\omega^{-u^2+cu+d}
=\frac{\mathrm i}{\sqrt3}(1+2\omega^2)\omega^{d+c^2}
=\omega^{d+c^2}.
$$

For fixed $u$, the displayed block in $x,z_0$ is unitary, because
two distinct rows differ by a nonconstant linear term in $z_0$.
The row and column sets for different $u$ are disjoint. Thus each
paired block is a unitary between the two nine-dimensional coordinate
spaces. Consequently $WW^*$ is the projection onto the ordinary
cells, with

$$
\|WW^*-I\|_F^2=9\cdot15^t,\qquad \|W\|_{\rm op}\le1 .
$$

## 6. The two errors and the conference matrix

Although $W$ and $R$ may overlap in their row spaces, expansion gives

$$
\|KK^*-I\|_F
\le \|WW^*-I\|_F+2\|W\|_{\rm op}\|R\|_F+\|RR^*\|_F
=O(27^{t/2}).
$$

Every supported entry joins opposite colours except for the nine
copies of the loop of $M_t$. Thus

$$
\|K-PK-KP\|_F^2=9\cdot3^{1-2t}.
$$

Set

$$
A_0=\sqrt m\,UPV^*,\qquad A_1=\sqrt m\,U(I-P)V^*.
$$

Only one intermediate index contributes to each entry of $UV^*$,
since $U$ fixes the first coordinate and $V$ the second. Thus
$A_0,A_1$ have disjoint supports and their sum is ternary. Moreover
$A_0A_1^*=0$ and $A_0A_0^*+A_1A_1^*=mI$. Since $K^*=-K$, the cross term is

$$
\mathcal X=A_0D^*+DA_1^*=mU(K-PK-KP)U^*.
$$

Hence $\mathcal X^*=-\mathcal X$ and $\|\mathcal X\|_F^2=9m^2\,3^{1-2t}$.

Take a multiplicative character $\chi$ of order three on $\mathbb F_q$,
which exists since $3\mid q-1$, and set $\chi(0)=0$. Define a symmetric
matrix $C$ indexed by $\mathbb F_q\cup\{\infty\}$ by
$C_{ab}=\chi(a-b)$ for finite indices, with zero at $(\infty,\infty)$
and ones elsewhere in the added row and column. Symmetry follows from
characteristic two. For finite $a\ne b$, the ratios $(a-x)/(b-x)$ for
$x\ne b$ run over $\mathbb F_q\setminus\{1\}$, so the finite inner
product is $-1$, cancelled by the added coordinate. The character sum
gives orthogonality to the added row. Hence $CC^*=qI$, and counting
the three character values gives $\|C-\overline C\|_F^2=2q(q-1)$.

Now the matrix

$$
H=C\otimes A_0+\overline C\otimes A_1+I_{q+1}\otimes D
$$

is ternary. Block multiplication, using $C^*=\overline C$ and
$\mathcal X^*=-\mathcal X$, gives

$$
HH^*-nI
=I_{q+1}\otimes(DD^*-mI)+(C-\overline C)\otimes \mathcal X .
$$

The two terms have disjoint block supports. Taking squared Frobenius
norms yields

$$
\frac{Q(H)}{n^2}
=\frac{q(q-1)}{(q+1)^2}\,9\cdot3^{1-2t}
+\frac{\|KK^*-I\|_F^2}{2(q+1)} .
$$

This proves the energy estimate. In the least-power choice,
$27^t/q\le3^{-2t}$ and $3^{8t+3}\le n\le5\cdot 3^{8t+3}$.
If $1+x_j$ are the eigenvalues of $HH^*/n$, then $\sum_j x_j=0$ and
$\sum_j x_j^2=2Q(H)/n^2=o(1)$. Thus $\max_j|x_j|=o(1)$ and the
logarithm expansion gives

$$
\log\frac{|\det H|}{n^{n/2}}
=-\frac{Q(H)}{2n^2}(1+o(1)).
$$

This proves the theorem.

## 7. Relative gaps between successful orders

**Corollary.** For every sufficiently large real $x$ one can choose
$n\ge x$ with $n/x\to1$, $3\mid n$ and no $BH(n,3)$, such that

$$
0<1-\frac{D_3(n)}{n^{n/2}}\le x^{-1/4+o(1)}.
$$

Put $Y=\log_4(x/27)$, $\theta=3\log_4 3$, and $T=Y/(8\log_4 3)$.
For integers $t\in[T-\sqrt T,T]$, set $s=\lceil Y-\theta t\rceil$.
Then $s\ge5t\log_4 3$ as required. The excess $s+\theta t-Y$ is the
fractional part of $\theta t-Y$. These points on the circle form a
segment of increasing length with fixed irrational step $\theta$.
Its maximum circular gap tends to zero independently of the starting
point. Indeed, pigeonholing gives a positive multiple of the step
arbitrarily close to an integer, and iterating that multiple to cover
one circuit gives an arbitrarily fine finite net. Every longer segment
contains a translate of the net.

We may thus choose $t$ with $0\le s+\theta t-Y=o(1)$. Then
$n/x=4^{s+\theta t-Y}(1+4^{-s})=1+o(1)$ and
$3^{-2t}=x^{-1/4+o(1)}$, as claimed. This does not estimate the
maximum at every intervening order.

## 8. What changes at the orders of the repository?

Every order here is divisible by nine. For orders such as 15 and 51,
which have just one factor of three, the [support obstruction](obstruction.md)
explains why simply varying the two unitary bases while keeping a
unique intermediate index and a skew-Hermitian cross term cannot work.
