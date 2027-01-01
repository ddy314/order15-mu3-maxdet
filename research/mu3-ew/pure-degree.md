# A linear energy bound from the two-sided Gram identity

**Theorem.** Suppose $n\equiv15\pmod{18}$ and $H$ is an order-$n$
matrix over $\mu_3$ with just one row colour and just one column colour.
Then

$$
 Q(H)\ge 6n-18\sqrt{2n}.
$$

The assertion includes supports with isolated vertices. The main step is
to compare *two* coefficients of $HSH^*$ whose corresponding edges in
the row support have a common endpoint. The comparison forces the
corresponding rows of the Gram perturbation to be proportional.

Write

$$
 HH^*=nI+3T,\quad H^*H=nI+3S,\quad
 D=\|T\|_F^2=\|S\|_F^2=2Q(H)/9 .
$$

Both perturbations are Hermitian, have zero diagonal and have entries in
$\mathbb Z[\omega]$ by the colour rule. Put $m=n/3$, so $m$ is odd
and $m\equiv-1\pmod3$. We will use the obstruction

$$
 \det(mI+T)\not\equiv-1\pmod3. \tag{1}
$$

Indeed $3^n\det(mI+T)=|\det H|^2$ is an Eisenstein norm. Such a norm
$a^2-ab+b^2$ is a square modulo three. If divisible by three, then
$a+b\equiv0\pmod3$, so the element $a+b\omega$ is divisible by
$1-\omega$. Dividing repeatedly by this element of norm three proves
(1). In particular $T\ne0$.

Suppose for contradiction that

$$ D<4n/3-4\sqrt{2n}. \tag{2} $$

## 1. Bounding the largest weighted degree on one side

Let $u,v$ count the nonzero rows of $T,S$ respectively, oriented by
adjunction so $u\le v$. Write $d_i=(T^2)_{ii}$, $d'_j=(S^2)_{jj}$ and
$x=n/u$. All positive $d'_j$ are at least $x$ and $uv\ge2n$.
In fact the $n-u$ isolated rows of $H$ form a matrix $Y$ with
$YY^*=nI$ and $YS=0$ by $TH=HS$. The projection $I-Y^*Y/n$ has
diagonal $1/x$. Its restriction to the support of a nonzero column
of $S$ has trace at least one, and its restriction to all $v$ active
coordinates has trace at least $\operatorname{rank}S\ge2$. Every
nonzero entry has squared modulus at least one. This proves both
claims, also for empty $Y$. In particular $D\ge vx\ge n$.

For $d=d_i\ge x$, the row norm in $TH=HS$ gives

$$
 (n-3\sqrt D)d
 \le nd+3(T^3)_{ii}
 \le\sum_{j:d'_j>0}\min(d,d'_j)^2
 \le xD+d(D-vx).
$$

Here $\|T\|_{\rm op}\le\sqrt D$ and $|(TH)_{ij}|\le\min(d_i,d'_j)$
by the triangle inequality on both sides. For $z\ge x$ use
$\min(d,z)^2\le xz+d(z-x)$. Put $t=v/u\ge1$. Since $vx=nt$,
(2) gives $n-3\sqrt D-D+vx>n(t-1/3)$. Hence

$$
 d\le\frac{4x}{3t-1}\le\sqrt{2n}
$$

using $x\le\sqrt{nt/2}$ and $2\sqrt t\le3t-1$.
For $d<x$ we have $x\le\sqrt{nt/2}<\sqrt{2n}$ since $nt\le D$.
Thus $L=\max_i d_i\le\sqrt{2n}$. Since $D\ge n$, (2) gives
$n>288$ and hence $L<n/12$. The opposite moment bound gives

$$
 (n-3\sqrt D)d'_j\le \sum_i |(TH)_{ij}|^2
 \le\sum_i d_i^2\le LD,
 \qquad d'_j\le4L/3,
$$

where $D<(4/3)(n-3\sqrt D)$ follows from (2).

## 2. Shared neighbours force proportionality

The two-sided identity is

$$ HSH^*=nT+3T^2. \tag{3} $$

Every entry of $T^2$ has modulus at most $L$. Every entry of $HSH^*$
has modulus at most $\sum_{j,k}|S_{jk}|\le D$. Thus all nonzero
entries of $T$ have modulus one by (2), since the next possible
modulus is $\sqrt3$. Write each unit as a sign times a third root.
**All edges of $T$ have the same sign.** Indeed rotate the entries
of (3) corresponding to two oppositely signed edges by the conjugates
of their respective units and add real parts. The result is at least
$2(n-3L)$. In the expansion on the left each unit $S_{jk}$ contributes
at most $3/2$, since one term belongs to $\mu_3$ and the other to
$-\mu_3$. Each nonunit contributes at most
$2|S_{jk}|\le(3/2)|S_{jk}|^2$. Thus $2(n-3L)\le3D/2$, contrary
to (2).

All nonzero entries of $S$ are units of this same sign. Indeed in
$H^*TH=nS+3S^2$, each correction entry has modulus at most $4L$.
Since $D+4L<4n/3$, a nonunit is impossible. If a unit of $S$ had
opposite sign, rotating its equation as before gives
$n-4L\le D/2$, impossible since $L<n/12$.

Let $a,b$ have a common neighbour $c$ in the support of $T$. By
multiplying a row of $H$ by a third root, assume
$T_{ac}=T_{bc}=\eta$. For the comparison of these two edges define

$$
 J=\{j:H_{aj}\ne H_{bj}\},\qquad
 W=\sum_{j\in J,k}|S_{jk}|^2 .
$$

Taking the real part after multiplying the sum of the two entries
of (3) by $\bar\eta$ gives

$$
 2(n-3L)\le 2D-\tfrac32W,\qquad W\le\tfrac43(D-n+3L).
$$

Indeed whenever $S_{jk}\ne0$ the two rotated summands are third
roots, distinct for $j\in J$. Then their real parts sum to at most
$1/2$. If the two rows of $T$ differ somewhere, say at $h$, put
$z=T_{ah}-T_{bh}$. Its modulus is one or $\sqrt3$. Subtracting the
entries of (3) at $a,h$ and $b,h$ and taking real parts after division
by $z$ gives

$$
 n-6L\le\frac32W\le2(D-n+3L)<2n/3-2L.
$$

To see the upper bound, only $j\in J$ contributes. When $|z|=1$
each nonzero real-part contribution is a difference between real
parts of two third roots, at most $3/2$. When $|z|=\sqrt3$ each
summand has modulus at most one. This contradicts $L<n/12$.
Undoing the scaling shows that rows sharing a neighbour are proportional.

## 3. The norm obstruction

The active components of $T$ are now complete bipartite graphs with
rank-one off-diagonal blocks. Indeed two vertices joined by an even
walk have proportional rows, hence cannot be adjacent by the zero
diagonal. Thus there are no odd cycles. Within either half of a
connected bipartite component all neighbourhoods coincide.

If $T$ has no isolate, then $u=v=n$ and the bound in §1 gives
$d_i\le2$. There is a leaf since $D<4n/3$. Reducing $TH=HS$
modulo $1-\omega$ makes $H$ all ones, so all row sums of $T$ are
congruent. The common edge sign implies that all degrees are congruent
modulo three. They must then all equal one, impossible at odd order.

If $T$ has an isolate then $S$ has one too. Indeed the corresponding
row of $H$ annihilates $S$, precluding a leaf, and $D<2n$. A column
of $H$ at an isolate of $S$ is annihilated by $T$. Reducing modulo
$1-\omega$, the common edge sign now implies that all degrees of
$T$ are divisible by three. Thus in each component with parts $a,b$,
both sizes are divisible by three. Its two nonzero eigenvalues are
$\pm\sqrt{ab}$ by rank one and the sum of squared edge moduli. With
$c$ such components we obtain

$$
 \det(mI+T)=m^{n-2c}\prod_{(a,b)}(m^2-ab)
 \equiv-1\pmod3,
$$

contradicting (1) and proving the theorem.
