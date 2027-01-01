# A norm obstruction on the common zero eigenspace

Let $K=\mathbb Q(\omega)$, with $\omega$ a primitive third root, and
write $a\sim b$ for nonzero rational numbers whose quotient is
$z\bar z$ for some $z\in K^\times$. Let $H$ be a square matrix of
order $n$ over $K$, and let $c$ be a nonzero rational number. Put

$$
T=(HH^*-nI)/c,\qquad S=(H^*H-nI)/c.
$$

They have the same spectrum, and we write $r$ for their common rank.
We make no entrywise assumption on $H$ in the next result.

**Theorem.** Choose any nonsingular principal submatrices $T_0,S_0$
of order $r$. Such choices exist, and

$$ n^{n-r}\sim \det T_0/\det S_0. \tag{1} $$

The empty determinant is one. In particular, if $n$ is odd and
is not a norm from $K$, the supports of $T,S$ cannot both be
bipartite with zero diagonal. This holds at all $n\equiv15\bmod18$.
It also applies at obstructed orders with arbitrarily many factors of
three. There is no restriction on edge weights, component sizes,
multiplicities of nonzero eigenvalues or the number of isolates.

## Proof

For a subspace $V$ defined over $K$ use the determinant of the Gram
matrix of any $K$-basis in the standard inner product. Its class
$d(V)$ under $\sim$ is well-defined by change of basis. In particular
$d(V)d(V^\perp)\sim1$.

Let $B$ be a matrix whose columns are a $K$-basis of the image of $T$.
There is an invertible Hermitian matrix $L$ over $K$ such that
$T=BLB^*$. Indeed use $(B^*B)^{-1}B^*$ as a left inverse and the
orthogonal projection onto the image. On that image the representing
matrix is $LB^*B$. Thus the product $p$ of the nonzero eigenvalues is
$\det L\cdot\det(B^*B)$. It is rational by the characteristic polynomial.
For any choice $I$ of $r$ row indices,

$$ \det T_{I,I}=\det L\cdot|\det B_{I,*}|^2. $$

Some such minor is nonzero since $B$ has rank $r$, and every nonzero
one gives

$$ d(\ker T)\sim 1/d(\operatorname{im}T)\sim \det T_0/p. $$

The same statement holds for $S$ with the **same** $p$.
Since $TH=HS$, the map $H$ sends $\ker S$ into $\ker T$.
On that subspace $H^*H=nI$, so it is an isomorphism that scales
inner products by $n$. Hence
$d(\ker T)\sim n^{n-r}d(\ker S)$, proving (1).

In a bipartite support the form is
$\left(\begin{smallmatrix}0&A\\A^*&0\end{smallmatrix}\right)$,
so $r=2k$ where $k$ is the rank of $A$. Use any nonsingular
$k$-square minor $A_0$ in both off-diagonal blocks. The resulting
principal determinant is $(-1)^k|\det A_0|^2$. If both supports were
bipartite, the signs would cancel in (1) and $n^{n-2k}$ would be
a norm. For odd $n$ this makes $n$ itself a norm, a contradiction.
At $n\equiv15\bmod18$, $n/3\equiv2\bmod3$, so some prime congruent
to two modulo three has odd valuation in $n$. Such a prime remains
inert and has even valuation in every nonzero norm, including quotients.

## Beyond bipartite supports

More generally, when $r=2k$ it suffices that on **each** side there
is a totally isotropic subspace of dimension $n-k$ for the corresponding
Hermitian form. For instance $n-k$ mutually orthogonal rows and
$n-k$ mutually orthogonal columns of a ternary $H$ suffice.

Indeed after quotienting by the radical, the image of each such
subspace has dimension at least $k$ and hence exactly $k$, by
nondegeneracy. Complete its basis to a basis of the quotient over
$K$. The form has matrix
$\left(\begin{smallmatrix}0&A\\ A^*&D\end{smallmatrix}\right)$
with $A$ invertible of order $k$, and has determinant
$(-1)^k|\det A|^2$. This quotient determinant is equivalent to any
nonsingular principal determinant of full rank, since the corresponding
coordinate vectors give another basis of the quotient. Apply (1)
as before.

For a ternary matrix of odd order $n$ that is not a norm, this yields
a rank bound. If it contains $n-k$ mutually orthogonal rows and also
$n-k$ mutually orthogonal columns, then

$$ \operatorname{rank}(HH^*-nI)\le 2k-1. $$

The elementary rank estimate gives at most $2k$ by the zero
$(n-k)$-square principal block. The preceding argument excludes equality.
