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

**Theorem.** Let $t$ be a positive odd integer, $r=3^{3t}$, $m=r^2$,
$q=4^s\ge3^{4t}$ with $s$ integral, and $n=m(q+1)$. No $BH(n,3)$
exists, but there is a matrix $H$ over $\mu_3$ with

$$
\frac{Q(H)}{n^2}
=\frac{q(q-1)}{(q+1)^2}\,3^{-t}+O(r/q),
\qquad
1-\frac{|\det H|}{n^{n/2}}=O(3^{-t}).
$$

The constants are uniform in $s$. Taking $q$ to be the smallest power
of four at least $3^{4t}$ gives $Q(H)=O(n^{2-1/10})$ and a relative
determinant deficit $O(n^{-1/10})$. In particular the limsup of
$D_3(n)/n^{n/2}$ over multiples of three without a $BH(n,3)$ is one.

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

$$X=A_0D^*+DA_1^*.$$

In two Fourier bases this is $m(K-PK-KP)$ up to unitary conjugation,
where $K$ is skew-Hermitian and $P$ is a diagonal projection.
An entry vanishes from this error as soon as exactly one of its
endpoints is selected by $P$. This tells us what to construct.
Arrange the support in two parts, leaving just one small loop, and
put quadratic phases on the support so the inverse transform is ternary.
Sections 1–3 construct the ingredients. Section 4 verifies the product.

## 1. A graph with affine lines as neighbourhoods

We need a symmetric neighbour relation on $\mathbb F_3^3$ with exactly
one loop and with every neighbourhood an affine line. Let $a,b,e$ be a
basis of this space. In the following construction $u$ ranges over
$\{a,-a\}$ and $v$ over $\{b,-b\}$ independently.

Start with the plane spanned by $a,b$, together with the six points
$\pm e$, $u-e$ and $v+e$. Make the following undirected joins.

* Give zero a loop and join it to $e$ and $-e$.
* Join $u$ to $e,-u,u-e$ and join $v$ to $-e,-v,v+e$.
* Join $u+v$ to $-u-v,u-e,v+e$.

Repeated specifications of the same edge count once. These fifteen
vertices form one connected component. The neighbourhoods at
$0,e,-e$ are the three coordinate lines through zero. Those prescribed
at $u,v,u+v$ each consist of three distinct points summing to zero.
At $u-e$ the neighbourhood is $u+\langle b\rangle$, and at $v+e$
it is $v+\langle a\rangle$. In particular every neighbourhood is a line.

The remaining twelve points form four disjoint lines
$u+e+\langle b\rangle$ and $v-e+\langle a\rangle$. Pair the lines
arbitrarily and, for each pair, join every point on one line to every
point on the other. This gives two further components of size six and
leaves zero as the only loop.

Writing $N(i)$ for the neighbourhood of $i$, choose directed labels
$h_{ij}\in\mathbb F_3$ with $h_{ji}=-h_{ij}$ and
$\sum_{j\in N(i)}h_{ij}=1$. In each component choose a rooted spanning
tree, set all labels outside the tree to zero and solve from the leaves
upwards, using the edge to the parent. The root equation follows because
each component has size divisible by three.

For any affine parametrization of $N(i)$, its labels are the values
of a polynomial $-u^2+bu+c$ in the line parameter $u\in\mathbb F_3$.
Indeed the sum of the three values is minus the quadratic coefficient.
We will use the identity

$$
\frac{\mathrm i}{\sqrt3}\sum_{u\in\mathbb F_3}\omega^{-u^2+bu+c}
=\frac{\mathrm i}{\sqrt3}(1+2\omega^2)\omega^{c+b^2}
=\omega^{c+b^2}.
$$

## 2. The diagonal block in Fourier coordinates

Let $A=(\mathbb F_3^3)^t=B\oplus\langle e\rangle$, where $e$ is the
last coordinate vector and $B$ has last coordinate zero. Use the
coordinate dot product. Write $i_e$ for the last coordinate of $i$.
Let $F_{xy}=r^{-1/2}\omega^{x\cdot y}$ for $x,y\in A$, and put
$U=I_r\otimes F$, $V=F\otimes I_r$. Both are unitary by character
orthogonality. Our diagonal block will be $D=\sqrt m\,UKV^*$.

Index $K$ by $A^2$, calling $y-i$ the displacement of $(i,y)$.
Specify the entries $K_{(i,y),(k,z)}$ for each pair of outer indices
$i,z$. Put $g=z-i$ and set all unspecified entries to zero.

**Case $g=0$.** Write $i=(i_1,\ldots,i_t)$ in triples. For $y=k=j$
with $j_a\in N(i_a)$ for every $a$, set

$$
K_{(i,j),(j,i)}=\prod_{a=1}^t
\frac{\mathrm i}{\sqrt3}\,\omega^{h_{i_a j_a}} .
$$

This part is skew-Hermitian since $t$ is odd.

**Case $g\ne0$.** Choose one representative $c$ of each pair
$\{c,-c\}$ of nonzero elements of $B$, and fix one of the chosen
representatives $c_0$. For each $g=c+b e$ with $c$ chosen and
$b\in\mathbb F_3$, and also for $g=e$, take three entries indexed by
$u\in\mathbb F_3$. Use the following displacement and exponent.

| $g$ | $v$ | $h$ |
|---|---|---|
| $c+b e$ | $c+u e$ | $-u^2+i_e u+b^2$ |
| $e$ | $c_0+u e$ | $-u^2+i_e u$ |

Set $y=i+v$, $k=z+v$ and

$$
K_{(i,y),(k,z)}=\frac{\mathrm i}{\sqrt3}\omega^h .
$$

For the remaining $g$ use the negative conjugate transpose of these
entries. This is unambiguous, as transposition changes $g$ to $-g$
and $v$ to $-v$. In the transposed cell the row's first coordinate
is $k$, and $i_e=k_e-g_e-u$. Thus, with $k$ and $g$ fixed, the new
exponent $-h$ still has leading coefficient $2=-1$ in $u$. This
completes the definition of $K^*=-K$.

To see that $D$ is ternary, its $(i,x),(j,z)$ entry is

$$
\sum_{y,k\in A}K_{(i,y),(k,z)}\,\omega^{x\cdot y-k\cdot j}.
$$

When $g\ne0$, the pairs $(y,k)$ form an affine line and the dot products
add just an affine term in $u$. Section 1 gives a third root. When
$g=0$, the sum factors into $t$ such sums. Also every supported entry
of $K$ joins opposite displacements. Within displacement zero, the only
supported entry is at $(0,0),(0,0)$, with squared modulus $3^{-t}$.

## 3. Energy within the diagonal block

Write $K=W+R$, where $W$ consists of the cells with
$g\notin\langle e\rangle$. We claim $WW^*$ is the projection onto
the indices of displacement outside $\langle e\rangle$. Fix
$v=c+u e$ with $c$ chosen. Between rows $(i,i+v)$ and columns
$(k,k-v)$ the only supported positions are

$$
k=i+c+v+b e,\qquad b\in\mathbb F_3.
$$

Up to a row phase and translation, the action on functions of $i$ is

$$
f(i)\longmapsto\frac{1}{\sqrt3}\sum_{b\in\mathbb F_3}\omega^{b^2}f(i+b e).
$$

This is unitary. Within each coset of $\langle e\rangle$, distinct
shifted rows have zero inner product because the difference of their
quadratic exponents is a nonconstant linear polynomial. The block for
$-v$ is the negative adjoint. These blocks exhaust the claimed indices.
In particular $\|W\|_{\rm op}=1$ and $\|WW^*-I\|_F^2=3r$.

The $g=0$ part has at most one entry per row and column, of modulus
$3^{-t/2}$, with $r\,3^t$ entries. The $g=\pm e$ part also has at
most one per row and column, of modulus $1/\sqrt3$, with $6r$ entries.
Indeed its two orientations use disjoint displacement cosets, and
the displacement fixes $u$ and hence the opposite index. The parts
are entrywise disjoint. Therefore

$$
\|R\|_F^2=3r,\qquad
\|R\|_{\rm op}\le 3^{-t/2}+3^{-1/2},
$$

and the triangle inequality gives

$$
\|KK^*-I\|_F
\le\sqrt{3r}+(2+\|R\|_{\rm op})\|R\|_F=O(\sqrt r).
$$

It follows that $\|DD^*-mI\|_F^2=O(m^2 r)$.

## 4. Assembling the matrix

Let $P$ be the diagonal projection selecting one displacement from
every nonzero pair $\{v,-v\}$, excluding displacement zero. Set

$$
A_0=\sqrt m\,UPV^*,\qquad A_1=\sqrt m\,U(I-P)V^*.
$$

Only one intermediate index contributes to each entry of $UV^*$,
since $U$ fixes the first coordinate and $V$ the second. Thus
$A_0,A_1$ have disjoint supports and their sum is ternary. Moreover
$A_0A_1^*=0$ and $A_0A_0^*+A_1A_1^*=mI$. The cross term is

$$
X=A_0D^*+DA_1^*=mU(K-PK-KP)U^*.
$$

Exactly one endpoint of every supported entry with nonzero displacement
is selected. Only the single loop remains, so
$X^*=-X$ and $\|X\|_F^2=m^2\,3^{-t}$.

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

is ternary. Block multiplication gives

$$
HH^*-nI
=I_{q+1}\otimes(DD^*-mI)+(C-\overline C)\otimes X .
$$

The two terms have disjoint block supports. Taking squared Frobenius
norms yields

$$
\frac{Q(H)}{n^2}
=\frac{q(q-1)}{(q+1)^2}\,3^{-t}
+\frac{\|KK^*-I\|_F^2}{2(q+1)} .
$$

This proves the energy estimate, since $r/q\le3^{-t}$. In the
least-power choice, $3^{10t}\le n\le5\cdot3^{10t}$.
If $1+x_j$ are the
eigenvalues of $HH^*/n$, then $\sum_j x_j=0$ and
$\sum_j x_j^2=2Q(H)/n^2=o(1)$. Thus $\max_j|x_j|=o(1)$ and the
logarithm expansion gives

$$
\log\frac{|\det H|}{n^{n/2}}
=-\frac{Q(H)}{2n^2}(1+o(1)).
$$

This proves the theorem.

## 5. Relative gaps between successful orders

**Corollary.** For every sufficiently large real $x$ one can choose
$n\ge x$ with $n/x\to1$, $3\mid n$ and no $BH(n,3)$, such that

$$
0<1-\frac{D_3(n)}{n^{n/2}}\le x^{-1/10+o(1)}.
$$

Put $Y=\log_4 x$, $\theta=6\log_4 3$, and $T=Y/(10\log_4 3)$.
For odd integers $t\in[T-\sqrt T,T]$, set $s=\lceil Y-\theta t\rceil$.
Then $s\ge4t\log_4 3$ as required. The excess $s+\theta t-Y$ is the
fractional part of $\theta t-Y$. These points on the circle form a
segment of increasing length with fixed irrational step $2\theta$.
Its maximum circular gap tends to zero independently of the starting
point. Indeed, pigeonholing gives a positive multiple of the step
arbitrarily close to an integer, and iterating that multiple to cover
one circuit gives an arbitrarily fine finite net. Every longer segment
contains a translate of the net.

We may thus choose $t$ with $0\le s+\theta t-Y=o(1)$. Then
$n/x=4^{s+\theta t-Y}(1+4^{-s})=1+o(1)$ and
$3^{-t}=x^{-1/10+o(1)}$, as claimed. This does not estimate the
maximum at every intervening order.

## 6. What changes at the orders of the repository?

Every order here is divisible by nine. For orders such as 15 and 51,
which have just one factor of three, the [support obstruction](obstruction.md)
explains why simply varying the two unitary bases while keeping a
unique intermediate index and a skew-Hermitian cross term cannot work.
