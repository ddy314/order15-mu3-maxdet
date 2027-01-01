# A matching on one side forces the full bordered form

Let $n=2v+1\ge15$ be divisible by three and $H$ be an $n\times n$
matrix over $\mu_3=\{1,\omega,\omega^2\}$, where $\omega=e^{2\pi i/3}$.
Write $G=HH^*$, $K=H^*H$, and $\delta=1-\omega$.

**One-sided rigidity.** Suppose the rows other than one exceptional row
can be paired so that partners have inner products of squared modulus 9,
rows from different pairs are orthogonal, and each ordinary row meets
the exception in squared modulus 3.

No phase, column or determinant hypothesis is needed. Up to permutations,
third-root scalings and possibly complex conjugation, we obtain

$$
H=\begin{pmatrix} A&\omega^2{\bf1}\\ {\bf1}^T&1\end{pmatrix},
\quad G=\begin{pmatrix}nI+3P&\delta{\bf1}\\
\bar\delta{\bf1}^T&n\end{pmatrix},
\quad PA=AP,\qquad A{\bf1}=A^T{\bf1}=2{\bf1},
$$

where $P$ interchanges the members of each consecutive pair. The column
Gram has the same leading block and all exceptional links have squared
modulus 3. In particular,

$$
|\det H|^2=(n-3)^v(n+3)^{v-1}(n^2+3).
$$

This is the equality case of a simple energy estimate on the given
support. If the graph of nonorthogonal rows is a matching joined to one
vertex, the ordinary rows have a common colour by §3.2 of the
[manuscript](../../paper/paper.tex). Each pair therefore costs at least 9
and each exceptional link at least 3. Energy $15v$ forces the hypotheses.
The proof needs no census of possible Gram matrices.

## 1. At most one exceptional column

Recall the manuscript's colour rules. Rows of equal colour have inner
products divisible by 3 in $\mathbb Z[\omega]$. Different colours give
squared moduli congruent to 3 modulo 9. Both rules hold for columns.
The sum $Q$ of squared moduli above the diagonal is the same for $G$ and
$K$, since their traces of squares agree. Here $Q=15v\equiv6\pmod9$,
so the columns are mixed.

Ordinary row colours agree since different pairs are orthogonal.
Every ordinary link to the exception is then congruent to the same
choice of $\pm\delta$ modulo 3. After conjugation if needed, row
scalings make all those links $\delta$. Scale columns to make the last
row ones. With $L=G-nI$ we now have

$$
L=\begin{pmatrix}3U&\delta{\bf1}\\ \bar\delta{\bf1}^T&0\end{pmatrix}.
$$

The Hermitian matrix $U$ has sole nonzero entry $\beta_i\in\pm\mu_3$
in row $i$ at its partner $p(i)$. In particular $U^2=I$. The leading
block of $G$ is positive definite and its Schur complement is at least
$n-3(n-1)/(n-3)>0$. Thus $H$ is invertible and $\dim\ker L\le1$.

Write $n-k$ for the largest column colour size. If $k\ge3$, both $k$
and $n-k$ are at least 3, giving $Q\ge3k(n-k)\ge9(n-3)>15v$.
For $k=1,2$ consider the graph of nonzero inner products within the
largest class. If $r$ columns are isolated there, the corresponding
columns of $K-nI$ are supported on the $k$ exceptions. Since
$L=H(K-nI)H^{-1}$ has nullity at most one, $r\le k+1$.
At $k=2$ we would have $Q\ge6(n-2)+9(n-5)/2>15v$
by counting the edges needed to cover the nonisolates. This leaves
$k=1$ and at most two isolates.

## 2. No isolate can occur

Put the exceptional column last. Let $a_i=H_{in}$ for $i<n$ and write
$K_{nj}=\delta r_j$ for $j<n$. For an ordinary column $j$, the
ordinary rows of $LH=H(K-nI)$ give modulo 3
$\delta\equiv a_iK_{nj}$. As $a_i\equiv1\pmod\delta$, we have
$K_{nj}\equiv\delta\pmod3$. The bottom-right entry gives

$$\sum_{i<n}a_i=\sum_{j<n}\bar r_j.$$

There are at least $v-1$ ordinary edges, leaving at most 9 beyond
$9(v-1)+3(n-1)$. Thus each $r_j$ is in $\mu_3$ except possibly one
of the form $-2u$, $u\in\mu_3$. Indeed the only available link norms
are 3 and 12, and the congruence selects the indicated unit orbits.
If that larger link occurs there are exactly $v-1$ edges and two
isolates.

Suppose an isolate exists. There must be one, say $j$, with
$r_j\in\mu_3$. For all $i<n$,

$$3\beta_i H_{p(i),j}=\delta(a_i r_j-1).$$

Thus no $a_i$ equals $\bar r_j$. If every link is minimal, the sum
identity implies that the multisets of the $a_i$ and $\bar r_j$ agree,
a contradiction. Here we used that the only rational relation among
the three roots is a multiple of $1+\omega+\omega^2=0$.

If $r_b=-2u$ occurs, count its contribution as $-2$ copies of $\bar u$
and add one copy of each root to restore the total count $n-1$.
The missing $\bar r_j$ on the left forces $u=r_j$ and no other minimal
link with the same $r_j$. In fact $b$ must be the other isolate.
Otherwise the other isolate $j'$ has a minimal link and the same
argument forces $r_{j'}=u$, a contradiction. Dividing the two isolate
equations gives

$$
\frac{H_{p(i),b}}{H_{p(i),j}}
=\frac{-2a_i r_j-1}{a_i r_j-1}\in\{\omega,\omega^2\}.
$$

The two columns have equal entries only in the last row. Orthogonality
requires exactly $n/3$ equal entries, impossible.

All $2v$ ordinary columns are therefore covered. The energy forces
exactly $v$ edges, all of squared modulus 9, and all exceptional links
are minimal.

## 3. Phases cannot split into two groups

Write the leading block of $K-nI$ as $3V$ with
$V_{q(j),j}=\gamma_j\in\pm\mu_3$ at the partner of $j$.
Put $b_j=\bar r_j$. The $a_i$ and $b_j$ have identical multiplicities.
For ordinary indices the intertwining equation is

$$
3(\beta_i H_{p(i),j}-\gamma_j H_{i,q(j)})
=\delta(a_i/b_j-1).
$$

The right side has modulus 0 or 3. After division by 3 the two units
on the left have the same sign in $\pm\mu_3$ exactly when their
difference is zero. Indeed a nonzero difference within the same sign
has modulus $\sqrt3$, and opposite signs cannot coincide. Hence

$$
a_i=b_j\quad\Longleftrightarrow\quad
\operatorname{sign}\beta_i=\operatorname{sign}\gamma_j.
$$

The two lists have at most two labels, and partners share a label.
Suppose both labels occur, with multiplicities $l,m$. For a fixed row
$i$, restrict to columns with the opposite label. The equation becomes,
after a common sign change, a sum of two third roots equal to a fixed unit.
The two summands are then the two distinct roots other than the negative
of this unit. So row $p(i)$ omits one root on that set of columns.
Every ordinary row has sum $\delta$ and thus root counts
$n/3+1,n/3-1,n/3$. Consequently $l,m\le2n/3+1$, so
$l,m\ge n/3-2\ge3$.

Write $H=\left(\begin{smallmatrix}A&a\\{\bf1}^T&1\end{smallmatrix}\right)$.
The squared moduli of the exceptional column links sum to $3(n-1)$.
Computing this as the last diagonal entry of $K^2-nK=H^*LH$ gives

$$
3(n-1)=3a^*Ua+2\operatorname{Re}(\bar\delta{\bf1}^Ta).
$$

Since $2\operatorname{Re}(\bar\delta a_i)\le3$ and $a$ is constant
within pairs, $\mathbf1^TU{\bf1}=a^*Ua\ge0$. Thus

$$
\|A^*{\bf1}\|^2=n(n-1)+3{\bf1}^TU{\bf1}-|{\bf1}^Ta|^2
\ge n-1+3lm.
$$

But the last row of $LH=H(K-nI)$ gives
$\bar\delta\sum_i A_{ij}=3\gamma_j+\delta r_j$ for each $j$, so
$\|A^*{\bf1}\|^2\le(n-1)(1+\sqrt3)^2<8(n-1)$.
This contradicts $3lm\ge9(n-4)>7(n-1)$ for $n\ge15$.

## 4. The canonical form

All labels are now a common $\alpha$. Hence $UA=AV$ and
$AA^*=nI+3U-J$, $A^*A=nI+3V-J$. Hermiticity shows $U$ commutes
with $AA^*$, so $U$ commutes with $J$. Its row sums are therefore one
constant $\beta=\pm1$. The same applies to $V$, and the signs agree.
The exceptional-column identity reduces to
$3=3\beta+2\operatorname{Re}(\bar\delta\alpha)$, whence
$\beta=1$ and $\alpha=\omega^2$. The row and column sums of $A$ follow
from the exceptional links. Order the two matchings consecutively.
Finally the leading Gram has determinant $(n^2-9)^v$ and the Schur
complement is $(n^2+3)/(n+3)$, proving the determinant formula.

The [factorization and switches](switches.md) give the converse and
classify the order-15 factors of this form.
