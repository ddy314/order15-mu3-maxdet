# A support obstruction at orders divisible by three just once

Consider the [split construction](README.md). Let $U,V$ be unitary matrices
of order $m$ such that $F=\sqrt m\,UV^*$ is ternary. Assume that, at
each position $(i,j)$, exactly one index $k$ has
$U_{ik}\overline{V_{jk}}\ne0$. This is the property that lets an arbitrary
diagonal projection split the ternary matrix into two disjoint parts.

**Lemma.** If $9\nmid m$, at least one of $U,V$ is a monomial matrix.

Let $A,B$ be their respective zero-one support matrices with column
sizes $a_k,b_k$. The unique-index condition is $AB^T=J$.
The $k$th pair of columns contributes a rectangle of area $a_k b_k$.
Its entries in $UV^*$ have modulus $1/\sqrt m$ and the squared
Frobenius norm of the outer product is one, so $a_k b_k=m$.
In each column of $U$, the nonzero entries have constant modulus
and their ratios are third roots, as seen by comparison with a fixed
nonzero entry of the corresponding column of $V$. The same holds
for $V$. Orthogonality of distinct columns of $U$ therefore forces
their support intersection to have size divisible by three. Thus

$$
A^T A\equiv\operatorname{diag}(a_k)\pmod3,\qquad
B^T B\equiv\operatorname{diag}(b_k)\pmod3.
$$

From $A^T AB^T=A^T J$, if $3\nmid a_k$ then the $k$th column of $B$
is all ones, so $a_k=1$. The dual statement holds when $3\nmid b_k$.
If $9\nmid m$, every rectangle is consequently a full row or a full
column. For $m>1$ the two types cannot occur together because they
intersect. The case $m=1$ is immediate.

**Energy obstruction.** Suppose in addition that $m$ is odd and
$9\nmid m$. Use a diagonal zero-one projection $P$ and an $m\times m$ ternary
matrix $D$ used in every diagonal block. Put

$$
A_0=\sqrt m\,UPV^*,\quad A_1=\sqrt m\,U(I-P)V^*,\quad
K=m^{-1/2}U^*DV,\quad X=A_0D^*+DA_1^* .
$$

If $X^*=-X$, as in the construction, then $\|X\|_F^2\ge m^2$.
Indeed, split $K$ according to $P$ and $I-P$ of ranks $a,b$.
In this decomposition,

$$
\frac{U^*XU}{m}
=PK^*+K(I-P)
=\begin{pmatrix}
K_{11}^* & K_{21}^*+K_{12}\\
0 & K_{22}
\end{pmatrix}.
$$

Skew-Hermiticity forces $K_{21}^*=-K_{12}$. If $U$ is monomial,
every row of $K$ has norm one. If $V$ is monomial, every column
has norm one. Either case gives

$$
\|K_{11}\|_F^2-\|K_{22}\|_F^2=a-b,\qquad
\|X\|_F^2/m^2\ge |a-b|\ge1 .
$$

For the same cubic-character conference matrix $C$ of order $q+1$,
the resulting $H=C\otimes A_0+\overline C\otimes A_1+I\otimes D$
therefore has

$$
\frac{Q(H)}{m^2(q+1)^2}
\ \ge\ \frac{q(q-1)}{(q+1)^2}.
$$

This precludes convergence to the Hadamard bound within these
hypotheses. Indeed, if the normalized determinant tended to one, the
normalized Gram eigenvalues $\lambda_i$ would satisfy
$\sum_i(\lambda_i-1-\log\lambda_i)\to0$ by their trace. The summands
are nonnegative and quadratic near their unique zero at one, forcing
$\sum_i(\lambda_i-1)^2\to0$.

Since $q=4^s$ gives $3\nmid q+1$, this obstruction applies in particular
to attempts at orders $n\equiv15\pmod{18}$. It leaves open constructions
with a different splitting or without the skew-Hermitian cross term.
