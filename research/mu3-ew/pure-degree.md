# A linear energy bound from the two-sided Gram identity

**Theorem.** Suppose $n$ is an odd multiple of three and is not a
norm from $\mathbb Q(\omega)$. Let $H$ be an order-$n$
matrix over $\mu_3$ with just one row colour and just one column colour.
Then

$$
 Q(H)\ge 6n-18\sqrt{2n}.
$$

The assertion includes supports with isolated vertices and
arbitrarily high powers of three dividing the order.
The main step is to compare two coefficients of $HSH^*$ whose
corresponding edges have a common endpoint. The comparison forces
rows of the Gram perturbation to be proportional. Applying this
on both sides gives a contradiction on the common zero eigenspace.

Write

$$
 HH^*=nI+3T,\quad H^*H=nI+3S,\quad
 D=\|T\|_F^2=\|S\|_F^2=2Q(H)/9 .
$$

Both perturbations are Hermitian, have zero diagonal and have entries in
$\mathbb Z[\omega]$ by the colour rule. The [kernel obstruction](kernel.md) gives
$$
 T,S\ne0,\qquad\text{at least one support is not bipartite}. \tag{1}
$$
Indeed the norm assumption and oddness make simultaneous bipartite
supports impossible, while $T=0$ would imply $S=0$.

Suppose for contradiction that

$$ D<4n/3-4\sqrt{2n}. \tag{2} $$

## 1. Bounding the largest weighted degrees on both sides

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

We need to make the same comparison in both orientations.
Put $y=\sqrt{n/2}>12$ and $L_*=\max(\max d_i,\max d'_j)$.
We claim
$$
 L_*\le\sqrt{2n}\quad(12<y\le24),\qquad
 L_*\le\tfrac43\sqrt{2n}\quad(y>24).
$$
Only the first assertion for the opposite orientation needs
proof. Use the same moment inequality with $x'=n/v$,
$t'=u/v$. When $y\le24$, (2) gives $p=D/n<4/3-4/y\le7/6$,
so $t'\ge1/p\ge6/7$. Moreover
$$
 1-3\sqrt D/n-p+t'
 > t'-1/3+(4-\sqrt6)/y>t'-7/24 .
$$
For $d'_j\ge x'$ we get
$$
 \frac{d'_j}{\sqrt{2n}}
 \le \frac{p\sqrt{t'}}{2(t'-7/24)}<1
$$
using $x'\le\sqrt{nt'/2}$ and the decreasing right-hand factor
in $t'$ evaluated at $6/7$ with $p=7/6$.
For $d'_j<x'$ the assertion is immediate.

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

The remaining argument works in either orientation. Let $a,b$
have a common neighbour $c$ in the support of $T$. By
multiplying a row of $H$ by a third root, assume
$T_{ac}=T_{bc}=\eta$. For the comparison of these two edges define

$$
 J=\{j:H_{aj}\ne H_{bj}\},\qquad
 W=\sum_{j\in J,k}|S_{jk}|^2 .
$$

Taking the real part after multiplying the sum of the two entries
of (3) by $\bar\eta$ gives

$$
 2(n-3L_*)\le 2D-\tfrac32W,\qquad W\le\tfrac43(D-n+3L_*).
$$

Indeed whenever $S_{jk}\ne0$ the two rotated summands are third
roots, distinct for $j\in J$. Then their real parts sum to at most
$1/2$. If the two rows of $T$ differ somewhere, say at $h$, put
$z=T_{ah}-T_{bh}$. Its modulus is one or $\sqrt3$. Subtracting the
entries of (3) at $a,h$ and $b,h$ and taking real parts after division
by $z$ gives

$$
 n-6L_*\le\frac32W\le2(D-n+3L_*)<2n/3-8\sqrt{2n}+6L_*.
$$

To see the upper bound, only $j\in J$ contributes. When $|z|=1$
each nonzero real-part contribution is a difference between real
parts of two third roots, at most $3/2$. When $|z|=\sqrt3$ each
summand has modulus at most one. This would require
$12L_* > n/3+8\sqrt{2n}$. If $y\le24$ divide by $\sqrt{2n}$
to get $12>y/3+8$, contradicting $y>12$. If $y>24$ this would
give $16>y/3+8$, also impossible. Undoing the scaling shows
that rows sharing a neighbour are proportional on both sides.

## 3. The norm obstruction

The active components of each support are complete bipartite
graphs with rank-one off-diagonal blocks. Indeed two vertices
joined by an even walk have proportional rows, hence cannot be
adjacent by the zero diagonal. Thus there are no odd cycles.
Within either half of a connected bipartite component all
neighbourhoods coincide. This contradicts (1).
