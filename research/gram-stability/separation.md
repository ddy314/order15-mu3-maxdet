# Stability in the space of entries

Let $X,Y$ be square matrices of order $n$ over
$\mu_3=\{1,\omega,\omega^2\}$, $\omega=\exp(2\pi i/3)$. Write

$$
A_X=XX^*-nI,\quad B_X=X^*X-nI,\quad
Q(X)=\tfrac12\|A_X\|_F^2=\tfrac12\|B_X\|_F^2 .
$$

The distance $t=d(X,Y)$ counts differing entries in the given coordinates.
There is no quotient by equivalences. We first give a general separation
theorem. A sharper finite result for the paired factors follows in §3.
At order 51 it rules out a determinant improvement by changing up to
**41 entries**, in any pattern.

## 1. A gap and a local model

**Separation.** If $Q(X),Q(Y)\le E$ and $t\le n$, then

$$
3t(n-t)^2\le8E(n+\sqrt{2E}). \tag{1}
$$

In particular for $E=o(n^2)$ the sublevel set splits into classes of
diameter $O(E/n)$, with different classes at distance at least
$n-O(\sqrt E)$. All estimates here are uniform. Independently changing
the phase of an entire row preserves the energy and has distance $n$,
so the scale of separation is sharp whenever the sublevel is nonempty.

Put $D=Y-X$. Subtraction gives the exact identity

$$nD+YD^*X=A_YX-YB_X.$$

Each changed entry has modulus $\sqrt3$ in $D$, while each entry of
$YD^*X$ has modulus at most $\sqrt3\,t$. Taking Frobenius norms and
using $\|X\|_{\rm op}^2\le n+\sqrt{2E}$ and the same bound for $Y$
proves (1). If $t<n/2$ then $t=O(E/n)$, and otherwise $t\ge n-O(\sqrt E)$.
For sufficiently large $n$ the first relation is transitive by the
triangle inequality, as $E/n=o(n)$. The case $E=0$ recovers the
minimum size of a nonempty trade between ternary Hadamard matrices
(compare [the exact Hadamard trade bound, §7](https://hexagonmath.org/pdf/2612.11583v1#page=10)).

The regime $Q=o(n^2)$ is equivalent to $|\det X|/n^{n/2}\to1$. In fact,
for eigenvalues $1+x_i$ of $XX^*/n$ one has $\sum_i x_i=0$ and

$$
-\log(|\det X|^2/n^n)=\sum_i (x_i-\log(1+x_i)),\qquad
\sum_i x_i^2=2Q(X)/n^2 .
$$

The summands on the left are nonnegative and bounded away from zero
outside any neighbourhood of zero. Thus either condition forces
$\max_i|x_i|\to0$, and Taylor expansion proves the equivalence.

**Independent choices within a class.** For $Q(X)=O(n)$ one matrix of
complex numbers suffices to compare all bounded edits to first order.
Define

$$
U=2X-XX^*X/n=X-A_XX/n .
$$

For $t=O(1)$, with $\mathcal D$ the set of changed sites, put

$$
L=\sum_{(i,j)\in\mathcal D}
\big(|Y_{ij}-U_{ij}|^2-|X_{ij}-U_{ij}|^2\big).
$$

Then

$$
\frac{Q(Y)-Q(X)}n=L+O(n^{-1/2}),\qquad
n\log\frac{|\det X|^2}{|\det Y|^2}=L+O(n^{-1/2}). \tag{2}
$$

Thus the leading improvement is obtained by independently rounding
towards the closest third root. There are only $O(1)$ sites where the
original symbol is not the unique closest root, since
$\|U-X\|_F^2\le2Q(X)(n+\sqrt{2Q(X)})/n^2=O(1)$ and each such site
costs at least $3/4$ in this squared distance.

For the proof write $A=A_X$, $B=B_X$. Expanding $Q(Y)$ gives

$$
\begin{aligned}
Q(Y)-Q(X)={}&3nt+2\operatorname{Re}\operatorname{tr}(D^*AX)\\
 &+\operatorname{tr}(ADD^*)+\operatorname{tr}(BD^*D)+R,\\
R={}&\operatorname{Re}\operatorname{tr}((D^*Y)^2)
          -\tfrac12\operatorname{tr}((D^*D)^2). \tag{3}
\end{aligned}
$$

Indeed $A_Y-A=DX^*+XD^*+DD^*$. In its half squared norm the terms
$\|DX^*\|_F^2$ give $3nt+\operatorname{tr}(BD^*D)$, and the others
give $R$. The two traces involving $DD^*$ or $D^*D$ are $O(\sqrt n)$
for bounded $t$. In $R$ one sums over ordered pairs of changed sites
with bounded summands. The first two terms of (3) equal $nL$.
This proves the first formula, and $Q(Y)=O(n)$ as well. The Taylor
remainder for each log determinant above is bounded by a constant
times $\max|x_i|\sum x_i^2=O(n^{-3/2})$, proving the second formula.

## 2. A rectangle inequality for all distances

For the same $R$, with no assumption on $Q$ or $t$,

$$ R\ge-3t^2 . \tag{4}$$

The constant is sharp. A change of phase on a single row of a ternary
Hadamard matrix gives equality. The point is to couple the two diagonals
of each rectangle, since the estimate need not hold term by term.

For an ordered pair of changed sites $e=(i,j), f=(k,l)$ write
$a=(i,l), b=(k,j)$ and $\rho_s=Y_s/X_s$. Its contribution to $R/3$ is

$$
\operatorname{Re}\left[z
  \left(\rho_a\rho_b-\tfrac12(\rho_a-1)(\rho_b-1)\right)\right],
\quad z=\overline{D_eD_f}\,X_a X_b/3.
$$

Here $|z|=1$. If either of $a,b$ is unchanged the term is at least
$-1$. If both change with opposite multipliers, the parenthesis is
$-1/2$. If both have the same nontrivial multiplier $\rho$, it is
$(\rho-2)/2$. When $\rho_e=\rho_f$, one has $z\in-\mu_3$, since
$(\omega-1)^2=-3\omega$ and likewise for its conjugate. For these
three choices $\operatorname{Re}(z(\rho-2)/2)\ge-1$.

The only possible loss occurs when $\rho_e,\rho_f$ are opposite and
$\rho_a=\rho_b\ne1$. The first term is at least $-\sqrt7/2$.
Pair it with the ordered pair $(a,b)$, which contributes at least
$-1/2$ by the opposite-multiplier case. The map $(e,f)\mapsto(a,b)$
is an involution and these cases are disjoint. Their sum exceeds $-2$.
This also deals with coinciding rows or columns, where the exceptional
case cannot occur. Summing proves (4).

## 3. A finite radius around a paired factor

Take a paired $X$ in the [normal form](rigidity.md) at $n\ge15$.

$$
X=\begin{pmatrix}M&\omega^2{\bf1}\\ {\bf1}^T&1\end{pmatrix},
\quad M{\bf1}=M^T{\bf1}=2{\bf1},\quad
A_X=\begin{pmatrix}3P&\delta{\bf1}\\ \bar\delta{\bf1}^T&0\end{pmatrix},
\qquad\delta=1-\omega,
$$

where $P$ swaps the partners and $MP=PM$. Replacing the corner by
$\omega$ gives $X_1$ with the same energy and absolute determinant.
Indeed its links to the last row all change from $\delta$ to
$\bar\delta$. Conjugating $X_1$ and multiplying its last column by
$\omega$ puts it in the same normal form with core $\overline M$.

**Theorem.** Put $t=\min(d(Y,X),d(Y,X_1))$. Then

$$
Q(Y)-Q(X)\ge 3t(n-t-8). \tag{5}
$$

In particular for $0<t<n-8$ there is strict increase. For $n\ge51$,
if $0<t\le n-10$ then $|\det Y|<|\det X|$. These conclusions apply
around every equivalent or conjugate copy, with its own neutral change.

**Proof of (5).** Use the closer reference and normalize as above.
The corner either agrees or becomes $\omega^2$ in this normalization,
also when the reference is $X_1$ because $\omega\overline{\omega^2}
=\omega^2$. The three terms after $3nt$ and before $R$ in (3) are
$F(X,D)+F(X^T,D^T)$, where

$$F(X,D)=\operatorname{Re}\operatorname{tr}(D^*A_X X)
+\operatorname{tr}(A_XDD^*).$$

The transpose has the same form after multiplying the ordinary rows
by $\omega^2$ and the ordinary columns by $\omega$. Such simultaneous
changes of the two matrices preserve $F$. It suffices to show
$F(X,D)\ge-12t$.

Work in one column, writing $x_i$ for its entries and $\rho_i$ for the
multipliers. The contribution from an unordered row pair $i,k$ is

$$
\operatorname{Re}\big((A_X)_{ki}x_i\bar x_k
 (2\rho_i\bar\rho_k-\rho_i-\bar\rho_k)\big).
$$

For a matched pair the coefficient is in $3\mu_3$. If one of its entries
changes, the parenthesis is a difference of roots and the cost is at
worst $-9/2$. If both change the parenthesis is either 3 or twice a
difference of roots, giving at worst $-9$. Charge $9/2$ per changed
ordinary entry.

For a link to the last row $h=n$ split the parenthesis as

$$ (\bar\rho_h-1)+(\rho_i-1)(2\bar\rho_h-1). $$

The first part sums, in an ordinary column, to the real part of
$2\bar\delta(\bar\rho_h-1)$, at worst $-6$ when the last entry changes.
In the last column it gives zero or
$(n-1)\operatorname{Re}(\bar\delta\omega^2(\omega-1))=3(n-1)/2$.
For the second part, each changed ordinary entry costs at worst $-15/2$.
Indeed $\bar\delta x_i\bar x_h(\rho_i-1)\in\pm3\mu_3$, and
$|\operatorname{Re}(u(2\bar\rho_h-1))|\le5/2$ for $u\in\mu_3$.
This gives the asserted $-12t$, and (3)–(4) prove (5).

**From energy to determinant.** Suppose $n\ge51$ and
$|\det Y|\ge|\det X|$. With $v=(n-1)/2$ the determinant formula gives

$$
-\log(|\det Y|^2/n^n)\le
-v\log(1-9/n^2)+\log(1+3/n)-\log(1+3/n^2)
\le \frac{15}{2n}.
$$

Use $-\log(1-u)\le u/(1-u)$ for the last inequality. For $x>-1$,
Jensen's inequality with density $2z$ on $[0,1]$ gives

$$
x-\log(1+x)=x^2\int_0^1\frac{z}{1+xz}\,dz
\ge\frac{x^2}{2(1+2x/3)} .
$$

At $x=2/3$ this lower bound is $2/13>15/(2n)$. Since the left side
is increasing for $x\ge0$, all eigenvalue deviations of $YY^*/n$ are
below $2/3$. Summing gives $Q(Y)\le(13/9)(15n/2)$, hence

$$ Q(Y)-Q(X)\le10n/3+15/2<6(n-10). $$

For $2\le t\le n-10$ this contradicts (5) by concavity.

For a single change at the corner the squared link moduli rise from
3 to 9, giving an increase of $6(n-1)$, also impossible. Elsewhere
we use the exact inverse. Put $a=\omega^2$, $s=2-(n-1)a$,
so $|s|^2=n^2+3$. Direct multiplication using
$MM^*=nI+3P-J$ gives

$$
X^{-1}=\begin{pmatrix}
\frac{(nI-3P)M^*}{n^2-9}
+\frac{1/s-2/(n+3)}{n-1}J & -a{\bf1}/s\\
-{\bf1}^T/s& 2/s
\end{pmatrix}.
$$

Away from the corner $|(X^{-1})_{ji}-\bar X_{ij}/n|\le8/n^2$.
In the core bound the two errors by $3/[n(n-3)]$ and $3/[n(n-1)]$,
and at the border use $|s+na|=\sqrt3$. Thus a single edit has

$$
\frac{|\det Y|}{|\det X|}
=|1+D_{ij}(X^{-1})_{ji}|
\le\sqrt{1-3/n+3/n^2}+8\sqrt3/n^2<1
$$

by $\sqrt{1-u}\le1-u/2$. This proves the theorem. The estimate is
local. It imposes no matching hypothesis on $Y$ and gives no global
maximality claim.
