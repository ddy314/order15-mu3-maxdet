# Odd ternary Hadamard orders from a quadratic change of basis

**Theorem.** For every $0<\eta<1/14$ and all sufficiently large
$X$ there is an **odd** ternary Hadamard order $M$ in
$$
 [X,X+O_\eta(X^{1-\eta})],\qquad
 v_3(M)\ge(1-2\eta)\log_3 X-O(1).
$$
The same holds to the left of $X$. This gives the large member
of the pair used in the [optimal power theorem](optimal-power.md).
The [general progression of exact orders](inflation.md) has much
smaller gaps, but only gives even orders at large scales.

The idea is to start with sixth roots. We arrange that an entry's
sign depends only on whether two labels agree. A symmetric matrix
over $\mathbb F_3$ detects agreement by its determinant, so the
sign is precisely the one produced by a quadratic Gauss sum.

## 1. A determinant for equality

Give each of at most $b$ labels a distinct word of length
$k=\lceil\log_3 b\rceil$ over $\mathbb F_3$. For a row word $x$
and column word $y$, set $h=2k+1$ and take the $h$-by-$h$ matrix
$T$ with diagonal one, successive superdiagonal entries
$$
 -(1+x_j-y_j),\quad -(1-x_j+y_j)\quad (j=1,\ldots,k),
$$
and zeros elsewhere. Thus
$$
 e_1^T T^{-1} e_h=\prod_j(1-(x_j-y_j)^2)=\mathbf1_{\{x=y\}} .
$$
The symmetric matrix
$$
 M(x,y)=
 \begin{pmatrix}
  0&T&e_h\\
  T^T&0&e_1\\
  e_h^T&e_1^T&1
 \end{pmatrix}
$$
has dimension $d=4k+3$. Every entry is a sum of a function of
$x$ and a function of $y$, and we can split it as
$M(x,y)=R(x)+C(y)$ with both parts symmetric. Its upper left
$2h$-square block has determinant $(-1)^h$ and inverse with
off-diagonal blocks $T^{-T},T^{-1}$. Thus
$$
 \det M(x,y)=(-1)^h(1-2\mathbf1_{\{x=y\}}).
 \tag{1}
$$
This is never zero, and changes sign exactly at equality.

## 2. Converting signs into third roots

Put $\omega=\exp(2\pi i/3)$. Let $\chi$ on $\mathbb F_3^\times$
take $1$ to $1$ and $-1$ to $-1$. For any nonsingular symmetric
matrix $M$ of dimension $d$ over $\mathbb F_3$ and vector $v$,
$$
 \sum_z\omega^{z^T M z+v^T z}
 =i^d 3^{d/2}\chi(\det M)\,\omega^{-v^T M^{-1}v/4}.
 \tag{2}
$$
Indeed completing the square removes the linear part. A change
of basis diagonalizes the form by successively splitting off a
vector of nonzero value, which exists by polarization. The two
one-dimensional sums are $1+2\omega=\sqrt3\,i$ and its conjugate.
A change of basis multiplies the determinant by a square.

Write $F_{uz}=3^{-d/2}\omega^{u^T z}$ for the unitary Fourier
matrix on $\mathbb F_3^d$. For the label test in (1) set
$$
 A_x=(-1)^h i^{-d} F\operatorname{diag}_z(\omega^{z^T R(x)z}),
 \qquad B_y=\operatorname{diag}_z(\omega^{z^T C(y)z})F .
$$
These are unitary, and (1) and (2) imply
$$
 3^{d/2}A_xB_y\quad\text{has all entries in}\quad
 (-1)^{\mathbf1_{\{x=y\}}}\mu_3 .
$$

Suppose now $Y$ is a sixth-root Hadamard matrix of order $s$.
Write $Y_{ij}=\varepsilon_{ij}\zeta_{ij}$ with
$\zeta_{ij}\in\mu_3$, $\varepsilon_{ij}=\pm1$. If
$\varepsilon_{ij}$ is a product of signs of such equality tests
on row and column labels, take tensor products of the corresponding
$A$'s for each row and $B$'s for each column. Denote them by
$U_i,V_j$, and let $D$ be the sum of the dimensions $d$ of the
tests. Form a block matrix with blocks
$$
 3^{D/2}Y_{ij}U_iV_j .
$$
The two signs cancel, so every entry is ternary. The matrix is
$3^{D/2}$ times $Y\otimes I_{3^D}$ multiplied on each side by a
block diagonal unitary, proving that it is a $BH(s3^D,3)$.

## 3. Two comparisons per affine plane

Let $p\ge5$ be prime. On the affine plane over $\mathbb F_p$,
let $L_s$ record the same-line relation in direction $s$,
including equality. Choose sixth roots $\varepsilon_s$ over
the $p+1$ directions with sum one, as follows.

* If $p\equiv1\bmod3$, take $-\omega,-\omega^2$ and fill the
  other directions with triples $1,\omega,\omega^2$.
* If $p\equiv2\bmod3$, take $-\omega,1,\omega$ and fill the
  other directions with those triples.

Put $Y=\sum_s\varepsilon_s L_s$. The diagonal entries are one,
and distinct points determine a unique direction. The relations
$L_s^2=pL_s$, $L_sL_t=J$ for $s\ne t$ and
$\sum_sL_s=pI+J$ give $YY^*=p^2I$ since
$\sum_{s\ne t}\varepsilon_s\overline{\varepsilon_t}=-p$.

In the first case compare the line labels of the two points
in each of the two negative directions. Thus the sign is positive
on the diagonal and correct off the diagonal. In the second
case compare their line labels in the unique negative direction
and also compare the points themselves, so the sign on the
diagonal is again positive. The two tests use at most $p$ and
$p^2$ labels respectively. Hence by Section 2 we get
$BH(p^2 3^D,3)$ with
$$
 D\le4\lceil\log_3 p\rceil+4\lceil2\log_3 p\rceil+6
 \le12\log_3 p+14.
$$

## 4. Rounding a square root

Fix $\eta$ as in the theorem and take $\epsilon>0$ so small that
$(14+\epsilon)\eta<1$. Let $P$ be the product of the primes
up to some constant $p_0\ge5$ large enough that
$14\le\epsilon\log_3 p$ for all primes $p>p_0$.
For every positive $u$ coprime to $P$, tensor the matrices
in Section 3 over the prime factors of $u$ with multiplicity.
Additional Fourier matrices of order three give
$$
 BH(3^a u^2,3)\quad\text{for every integer}\quad
 a\ge(12+\epsilon)\log_3 u . \tag{3}
$$

Choose $a=\lfloor(1-2\eta)\log_3 X\rfloor$ and round
$\sqrt{X/3^a}$ upwards to the next integer $u\equiv1\bmod P$.
The rounding costs at most $P$, and
$u\asymp X^\eta$. Therefore $a\ge(12+\epsilon)\log_3 u$ for
large $X$. The odd order $M=3^a u^2$ has $v_3(M)=a$ and
$M-X=O_\eta(X^{1-\eta})$. Rounding down proves the other
assertion.
