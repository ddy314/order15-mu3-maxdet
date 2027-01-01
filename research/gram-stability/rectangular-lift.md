# The norm test for rectangular patterns and simultaneous changes

Let $\mathcal T$ be the closed triangle with vertices the third
roots of unity $\mu_3$, and let $K=\mathbb Q(\omega)$ with
$\omega=e^{2\pi i/3}$. We allow enlargement of both the order
and the size of each block.

**Theorem.** Let $A$ be an arbitrary $r\times s$ complex matrix
and $\lambda>0$. There is an integer $h>0$ and a ternary Hadamard
matrix $X$ of order $n=\lambda h^2$ containing an $r$ by $s$
array of $h$ by $h$ blocks with block averages $A$ if and only if
$$
 \lambda\in\mathbb Q,\qquad
 A_{ij}\in\mathcal T\cap K,\qquad
 \|A\|_{\rm op}^2\le\lambda. \tag{1}
$$
The block rows use disjoint sets of rows, and likewise the block
columns. In the construction each block separately even has all
row and column averages equal to its prescribed value.

For an array already over $\mu_3$ the blocks must be constant.
Thus the infimum of $n/h^2$ for embedding constant copies of
that array is exactly $\|A\|_{\rm op}^2$. It is attained precisely
when this number is rational. No symmetry, integrality of the
norm, or assumption on any other singular value is required.

**Simultaneous changes.** Suppose $A'=A+D$ changes only entries
in $\mu_3$ to other entries in $\mu_3$. We want to change the
corresponding constant blocks of $X$ and nothing else, still
obtaining a ternary Hadamard matrix. Under (1) this is possible
exactly when
$$
 A'A'^*=AA^*,\qquad D(\lambda I_s-A^*A)=0. \tag{2}
$$
One choice of $X$ works simultaneously for every alternative
$A'$ satisfying (2). Pairwise distances between the resulting
matrices are the entrywise distances of the patterns multiplied
by $h^2$.

## 1. Why these conditions are necessary

The order and the arithmetic of averages give the first two
conditions of (1). Let $P,Q$ be the normalized row and column
indicator matrices. Then $P^*XQ=hA$, giving the norm bound.
A change of the specified blocks replaces $X$ by $X+hPDQ^*$.
Comparing row Grams on the range of $P$ yields $A'A'^*=AA^*$.
Comparing between this range and its orthogonal complement gives
$$
 DQ^*X^*(I-PP^*)=0.
$$
Multiply on the right by $XQ$ to obtain the other equality in
(2). This argument used only the overall averages in each block.

Conversely the product of $DQ^*X^*(I-PP^*)$ with its adjoint is
$h^2 D(\lambda I_s-A^*A)D^*$. Hence (2) implies that the cross
term vanishes too. The remaining Gram block is unchanged.
Thus **every** embedding works for all the alternatives once an
embedding exists.

## 2. A rational decomposition of the spectral defect

Assume (1). On the union of the spectra of $AA^*$ and $A^*A$
there are finitely many polynomials $f_1,\ldots,f_d$ with rational
coefficients satisfying
$$
 \sum_{j=1}^d f_j(x)^2=\lambda-x,\qquad |f_j(x)|\le1/2. \tag{3}
$$
A zero defect permits the empty sum.

The characteristic polynomials are rational since their coefficients
are real and belong to $K$. Let $\Lambda$ be the set of distinct
eigenvalues strictly below $\lambda$. The monic polynomial
$g(x)=\prod_{t\in\Lambda}(x-t)$ is rational by taking the squarefree
part of the product of the characteristic polynomials and removing
the possible root $\lambda$. Suppose $\Lambda$ is nonempty.

For $k=|\Lambda|$, let $v(x)=(1,x,\ldots,x^{k-1})^T$ and set
$$
 G=\sum_{t\in\Lambda}(\lambda-t)v(t)v(t)^T.
$$
The entries are rational by the power sums of $g$. The matrix
with columns $v(t)$ is invertible by the Vandermonde determinant,
so $G$ is positive definite. Inverting this factorization gives
$v(t)^T G^{-1}v(t)=1/(\lambda-t)$. Hence
$$
 (\lambda-x)^2v(x)^T G^{-1}v(x)=\lambda-x
$$
at every required $x$, including $\lambda$ itself.

Complete squares by rational elimination on $G^{-1}$. This gives
a sum of squares of rational polynomials with positive rational
weights. For a term $(a/b)p(x)^2$ take $abL^2$ copies of
$p(x)/(bL)$, for positive integers $a,b$ and a sufficiently large
integer $L$. The squares still give the same sum and each value
has modulus at most $1/2$ on the spectra. This proves (3).

## 3. Constructing the embedding

Use the real symmetric signed permutation matrices $L_j$ on
$\mathbb F_2^d$ from [Section 3 of the lifting proof](lifting-lemma.md).
They have disjoint supports, square to the identity and pairwise
anticommute. Put
$$
 \begin{aligned}
 A_0&=I_{2^d}\otimes A,\\
 R&=\sum_j L_j\otimes f_j(AA^*),&
 S&=\sum_j L_j\otimes f_j(A^*A).
 \end{aligned}
$$
These are over $K$. The matrices $R,S$ are Hermitian with all
entries of modulus at most $1/2$, by disjointness and (3).
They therefore have entries in $\mathcal T$. Functional calculus
gives $RA_0=A_0 S$. By anticommutation, (3) gives
$$
 R^2=\lambda I-A_0A_0^*,\qquad S^2=\lambda I-A_0^*A_0 .
$$
The square matrix
$$
 B=\begin{pmatrix} A_0&R\\-S&A_0^*\end{pmatrix}
$$
satisfies $BB^*=\lambda I$ and has entries in $\mathcal T\cap K$,
since the triangle contains the disk of radius $1/2$ and is closed
under conjugation. The [square lifting theorem](lifting-lemma.md)
realizes $B$ as block averages. Retaining the sets corresponding
to one copy of $A$ gives the desired embedding.
