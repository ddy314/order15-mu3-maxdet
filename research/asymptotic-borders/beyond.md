# Breaking the three-halves energy scale at obstructed odd orders

Write $\omega=\exp(2\pi\mathrm i/3)$, $\mu_3=\{1,\omega,\omega^2\}$ and
$Q(H)=\|HH^*-nI\|_F^2/2$ for an order-$n$ matrix over $\mu_3$.

**Theorem.** For each positive integer $t$, take
$$
m=3^{3t+3},\qquad b=9m,\qquad q=2^{2r+1},\qquad n=b(q^2+1)
$$
with $r\ge1$. There is a ternary matrix $H$ of order $n$ satisfying
$$
 \frac{Q(H)}{n^2}
 =O\left(\frac{b^{-2/3}}q+\frac{b}{q^2}\right).
 \tag{A}
$$
No ternary Hadamard matrix of this order exists.
In particular, taking the least such $q\ge b^{5/3}$ gives
$$
 Q(H)=O(n^{19/13}),\qquad
 1-\frac{|\det H|}{n^{n/2}}=O(n^{-7/13}).
$$
The construction works at odd orders with many powers of three.
It uses a full border, as suggested by the
[scale obstruction for incomplete borders](rank-and-scale.md).
It leaves open the same energy estimate at $n\equiv15\bmod18$.

Indeed $n$ is odd and $q^2+1\equiv2\bmod3$, so some prime
$p\equiv2\bmod3$ occurs with odd valuation in $n^n$.
A nonzero Eisenstein norm $x^2-xy+y^2$ has even valuation at such
a prime. Divisibility forces $p\mid x,y$ since otherwise there
is a nontrivial cube root in the prime field, and one iterates.
A ternary determinant therefore cannot have squared modulus $n^n$.

## Strategy

We will use the affine plane of order $q$ with block size $b$.
The off-diagonal blocks will be ternary Hadamard matrices, one
per direction, summing to zero. All but six of the directions
will have zero interaction with the common diagonal block.
The interaction in each exceptional direction is normally the
leading cost. We make its squared norm $O(b^{4/3})$ while the
squared Gram norm of the diagonal block is $O(b^3)$.

Here is the intermediate construction needed in Sections 6 and 7.
There are unitaries $U,V$ of order $m$, a skew-Hermitian $K$ and
a diagonal projection $P$ with
$$
\begin{aligned}
 &D=\sqrt m\, UKV^*\text{ ternary},\qquad
 \|KK^*\|_F^2=O(m),\\
 &\sqrt m\,U\Lambda V^*\text{ ternary Hadamard for every
 diagonal }\Lambda\text{ over }\mu_3,\\
 &\|K-PK-KP\|_F^2=9\cdot3^{1-2t}.
\end{aligned}
\tag{B}
$$
We prove (B) by constructing an array of Fourier coefficients.
The support joins vertices of opposite colours except for nine
small loops. It is useful to work in two coordinate systems.
Before swapping parts of the two endpoints, all neighbourhoods
of the finite graph are affine lines. This makes the Fourier sums
elementary. After swapping, the graph is a forest with an isolated
loop, so it can be coloured and its fourth moment controlled.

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

Both lists follow from the joins in the line graph.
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
27 points $(p,b)$ of the resulting grid replace each directed edge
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
a string denotes the digits $b,p_1,p_2$ in that order, and a star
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

For a real symmetric matrix $B$ on the packed graph,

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

## 6. Norms and the exceptional directions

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

In particular $\|KK^*\|_F^2=O(m)$. For any diagonal matrix
$\Lambda$ over $\mu_3$ put $G(\Lambda)=\sqrt m\,U\Lambda V^*$.
This is ternary Hadamard. In each position only one diagonal entry
of $\Lambda$ contributes, since $U$ fixes the first coordinate and
$V$ the second. This proves (B).

Let $S$ and $T$ of order nine have rows and columns indexed by
$\mathbb F_3^2$, with
$$
 S_{xy}=\omega^{x\cdot y},\qquad
 T_{xy}=\omega^{-x\cdot x+x\cdot Ly+y\cdot y},
 \qquad L=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Both are ternary Hadamard by character orthogonality.
The matrix $Y=TS^*/9$ is unitary and Hermitian. Indeed,
$$
 Y_{xy}=-\frac13\,\omega^{x\cdot x-y\cdot y+2x\cdot Ly}
$$
by completing the square and using the two-variable Gauss sum
$(1+2\omega)^2=-3$. The exponent changes sign when $x,y$ are
exchanged since $L^T=-L$.

For each $v\in\mathbb F_3^2$, let $E_v$ be the diagonal matrix
with entries $\omega^{v\cdot x}$. The nine Hermitian unitaries
$Y_v=E_vYE_v^*$ satisfy $\sum_vY_v=-3I_9$, since the off-diagonal
characters sum to zero and $Y_{xx}=-1/3$. Each $Y_vS$ is ternary
Hadamard because $E_v^*S$ permutes the columns of $S$. Adjoining
three copies of $I_9$ to the $Y_v$ now gives a list of twelve
Hermitian unitaries summing to zero.

Use $F=D\otimes S$ for the diagonal. For any $Y'$ on this list set
$T'=G(\Lambda)\otimes Y'S$. Then
$$
 T'F^*+F(T')^*
 = b\, U(K\Lambda^*-\Lambda K) U^*\otimes Y'.
 \tag{C}
$$
This follows from $SS^*=9I_9$, $(Y')^*=Y'$ and $K^*=-K$.
In particular the expression vanishes for $\Lambda=I_m$.

Write $q+1=12a+9$ since $q=2^{2r+1}$ with $r\ge1$.
Take $a$ copies of the twelve blocks $G(I_m)\otimes Y'S$.
For the remaining nine blocks use three copies of the following
triple with $Y'=I_9$ and
$$
 \Lambda=I_m,\quad \Lambda_0=\omega P+\bar\omega(I_m-P),
 \quad\Lambda_0^* .
$$
These three blocks sum to zero because the three diagonal matrices
sum to zero. All $q+1$ blocks $T_s$ are ternary Hadamard of order $b$.
Only the two nonconstant choices per triple can contribute to (C).
For each of their diagonal matrices,
$$
 \|K\Lambda^*-\Lambda K\|_F^2
 =3\|K-PK-KP\|_F^2=27\cdot3^{1-2t}.
$$
Indeed the coefficient of $K_{xy}$ is zero when the colours differ,
and has modulus $\sqrt3$ otherwise. By (C),
$$
 \sum_s \|T_sF^*+FT_s^*\|_F^2
 = 6\cdot9 b^2\cdot 27\cdot3^{1-2t}=O(b^{4/3}).
 \tag{D}
$$
Also $\|FF^*-bI\|_F^2=9 b^2\|KK^*-I\|_F^2=O(b^3)$.

## 7. The affine plane and the energy

Take the $N=q^2$ points of the affine plane over $\mathbb F_q$.
For each of its $q+1$ directions $s$ let $B_s$ denote the matrix
recording whether two points lie on the same line in direction $s$,
including equal points. Then
$$
 B_s^2=qB_s,\qquad B_s B_u=J_N\quad(s\ne u),\qquad
 \sum_s B_s=qI_N+J_N.
$$
The identities count points on a line, intersections of two
nonparallel lines, and directions through two points.
Assign the $T_s$ of Section 6 bijectively to the directions,
counting repetitions. Let $\mathbf1_N$ be the column of ones and put
$$
 M=\sum_s B_s\otimes T_s,\qquad
 H=\begin{pmatrix}
 M+I_N\otimes F&\mathbf1_N\otimes T_0\\
 \mathbf1_N^T\otimes T_0& F
 \end{pmatrix},
$$
where $T_0=G(I_m)\otimes S$ and $J_N$ denotes the all-ones matrix. Since
$\sum_s T_s=0$, $M$ has zero diagonal blocks and annihilates vectors
constant on the plane. Each off-diagonal block is the corresponding
$T_s$, so $H$ is ternary. Direct multiplication gives
$$
 MM^*= b(NI_N-J_N)\otimes I_b.
$$
Indeed the same-direction terms contribute
$bq(qI_N+J_N)\otimes I_b$ and the remaining ones contribute
$-b(q+1)J_N\otimes I_b$.

The Gram error $HH^*-nI$ has $N+1$ identical diagonal blocks
$FF^*-bI$. The ordinary off-diagonal blocks are $T_sF^*+FT_s^*$,
and the blocks against the border vanish by (C) for $T_0$.
Each direction accounts for $N(q-1)$ ordered distinct pairs. Hence
$$
 2Q(H)=N(q-1)\sum_s\|T_sF^*+FT_s^*\|_F^2
     +(N+1)\|FF^*-bI\|_F^2.
$$
Using (D) now gives (A).

For the indicated choice $b^{5/3}\le q<4b^{5/3}$, we have
$n\asymp b^{13/3}$ and the right side of (A) is $O(b^{-7/3})$.
If $1+x_i$ are the eigenvalues of $HH^*/n$, then
$\sum_i x_i=0$ and $\sum_i x_i^2=2Q(H)/n^2=o(1)$.
Expanding $\log(1+x_i)$ uniformly proves the determinant estimate.

## 8. Orders with vanishing relative gaps

For every sufficiently large real $x$ one can also take $n\ge x$
with $n/x\to1$ and $Q(H)\le n^{19/13+o(1)}$.
To see this, write $q^2=4\cdot16^r$ and put
$$
 T=\frac{\log_3 x}{13},\qquad
 y_t=\log_{16}\!\left(\frac{x}{4\cdot3^{3t+5}}\right).
$$
Use integers $t\in[T-\sqrt T,T]$ and $r=\lceil y_t\rceil$.
Then $r\to\infty$ and $n\ge bq^2\ge x$. The excess $r-y_t$
is the fractional part of $-y_t$. Its step as $t$ increases by one
is the irrational number $3\log_{16}3$ modulo one. Every long
enough segment of this progression meets $[0,\varepsilon]$ for
each fixed $\varepsilon>0$. Indeed a positive multiple of the step
has arbitrarily small nonzero distance to an integer by pigeonholing,
and iterates of this multiple give an arbitrarily fine finite net
on the circle, as do all translates. Thus we can choose $r-y_t=o(1)$,
giving $n/x=16^{r-y_t}(1+q^{-2})\to1$. Since
$b=x^{3/13+o(1)}$ and $q=x^{5/13+o(1)}$, the result follows from (A).
