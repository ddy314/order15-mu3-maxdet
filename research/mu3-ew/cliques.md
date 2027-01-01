# A sharp determinant bound from minimum degree

Let $G$ be a positive semidefinite Hermitian matrix of order $v$
with diagonal one. Join two distinct indices when their entry
is nonzero. Write $d\ge1$ for an integer lower bound on the
degrees. Suppose every edge entry has modulus at least $a$,
where
$$
 0<a\le\min(1/4,3/v).
$$

**Theorem.** One has
$$
 \det G\le\big((1+da)(1-a)^d\big)^{v/(d+1)}.                  \tag{1}
$$
Equality holds precisely when the graph consists of disjoint
cliques of size $d+1$ and, after conjugation by a diagonal
unitary, every edge entry is $a$. Larger moduli can never
improve (1), even on an irregular graph.

The case $d=v-1$ gives the equicorrelation bound. For $d=1$
the extremal blocks are pairs, and for $d=2$ they are positive
triangles. At a ternary order $n\ge12$ with $3\mid n$, apply
(1) to any principal submatrix of $HH^*/n$ within one
exponent-sum colour whose graph has minimum degree at least
$d$, with $a=3/n$ by the [colour rule](two-exceptions.md).
The same works on the column side. In particular, for one
colour on the rows and at least two nonorthogonal partners
for every row,
$$
 Q(H)\ge9n,\qquad
 |\det H|^2\le\big((n+6)(n-3)^2\big)^{n/3}.                   \tag{2}
$$
The energy bound counts edges. Both bounds are attained
together at [infinitely many orders](positive-triangles.md).
The determinant conclusion assumes no upper bound on energy.

## 1. A trial matrix with the phases of the graph

Put $G=I+aT$ and let $Z$ be obtained from $T$ by replacing
each nonzero entry by its phase. Write
$$
 D=\operatorname{tr}Z^2,\qquad P=\operatorname{tr}(TZ),\qquad
 C=\operatorname{tr}(TZ^2).
$$
Here $D$ counts oriented edges and $P$ sums their moduli in $T$,
so $P\ge D\ge vd$. We can assume $G$ is positive definite.

For $0\le s\le a$ let $M=I+sT$ and $g=(1-s)(1+ds)$.
We have
$$
 -\log\det G=\int_0^a s\,\operatorname{tr}(TM^{-1}T)\,ds
$$
by differentiation and $\operatorname{tr}T=0$. A clique of
size $d+1$ with unit positive edge weights in $T$ has eigenvalues
$d,-1,\ldots,-1$. Its contribution to the trace per vertex
is $d/g$. On that block
$$
 M^{-1}T=(T-sdI)/g.
$$
This suggests testing the inverse on the entire graph with
$$
 L=\frac{vd}{Pg}\left(Z-\frac{sP}{v}I\right).
$$
The scalar shift makes $\operatorname{tr}(ML)=0$.
Expanding the nonnegative squared Frobenius norm of
$M^{-1/2}T-M^{1/2}L$ gives
$$
\begin{aligned}
 \operatorname{tr}(TM^{-1}T)
 &\ge 2\operatorname{tr}(TL)-\operatorname{tr}(ML^2)\\
 &=\frac{vd}{g}+
 \left(\frac{vd}{Pg}\right)^2
 \left((1+(d-1)s)\frac{P^2}{vd}-D-sC\right).
\end{aligned}                                                   \tag{3}
$$
Indeed the trace of $M(Z-sPI/v)^2$ is $D+sC-s^2P^2/v$.
The square term cancels with the corresponding term from $g$.

## 2. What the graph costs

Write $b=D-vd$, $h=P-D$. If the degrees are $d+x_i$, then
$x_i\ge0$ and $\sum_i x_i=b$. We claim
$$
 C\le(d-1)D+\sqrt D\, b+(v-2)h.                               \tag{4}
$$
On an oriented edge $ij$, the modulus of $(Z^2)_{ij}$ is at
most the number of common neighbours. For the unit part of
$|T_{ji}|$ this number is at most $d-1+\min(x_i,x_j)$. For
the excess $|T_{ji}|-1$ use $v-2$. Summing gives (4), since
$$
 \sum_{i\sim j}\min(x_i,x_j)
 \le\sqrt{D\sum_{i\sim j}x_ix_j}\le\sqrt D\, b
$$
over oriented edges.

Put
$$
 J=\int_0^a\frac{s^2}{g^2}\,ds,\qquad
 K=J^{-1}\int_0^a\frac{s}{g^2}\,ds,\qquad m=3/a .
$$
Then $m\ge\max(v,12)$ and $K>m/2-1$. If $d\ge2$,
$g$ is nondecreasing on $[0,a]$. Weighting the density
proportional to $s$ by $1/g^2$ decreases its mean of $s$
in the weak sense, so $1/K\le2a/3$. This follows also by
integrating $(s-t)(g(s)^{-2}-g(t)^{-2})\le0$ with weight
$st$. If $d=1$ then $1-a^2\le g\le1$ gives
$K\ge(1-a^2)^2 m/2\ge m/2-9/m$.
Consequently
$$
 K+d-1>\sqrt{vd},\qquad 2(K+d-1)>v-2 ,
$$
the first by $m/2+d-2-\sqrt{md}=(\sqrt d-\sqrt m/2)^2+m/4-2$.

## 3. Integrating the comparison

The integral of the first term of (3) against $s\,ds$ is
exactly the negative log of the right-hand side of (1).
The extra term integrates to $J(vd/P)^2$ times
$$
 (K+d-1)\frac{P^2}{vd}-KD-C .
$$
By (4) this last expression is at least
$$
 b\left((K+d-1)\frac D{vd}-\sqrt D\right)
 +h\left((K+d-1)\frac{2D+h}{vd}-(v-2)\right).
$$
Both coefficients are strictly positive since $D\ge vd$.
This proves (1) with a quantitative loss for extra edges or
extra modulus.

Equality requires $b=h=0$ and equality in (4). Thus every
vertex has degree $d$ and each adjacent pair has $d-1$ common
neighbours. Each component is a clique of size $d+1$.
Moreover all oriented triangle products must have real part
one in (4), hence equal one. Make the edges out of a single
vertex in each clique positive by diagonal unitary conjugation.
The triangle products make all its other edges positive too.
For $d=1$ the first scaling suffices. The converse is immediate
by the two clique eigenvalues.

In (2) if the column colouring is also pure, third-root
scalings suffice at equality. Indeed write the two Grams as
$nI+3T,nI+3S$ with $T,S$ over the Eisenstein integers.
Reducing $TH=HS$ modulo $1-\omega$ shows that every row sum
of $T$ has the same residue. On each triangle the unit weights
are $u_i\bar u_j$ with $u_i\in\pm\mu_3$. The three residues
$s_i=\pm1$ must have $s_i\sum_j s_j-1$ constant modulo three.
This forces the three signs to agree.
