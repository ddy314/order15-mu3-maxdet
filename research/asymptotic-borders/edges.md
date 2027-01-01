# The order as the number of edges of a graph

Let $\mu_3=\{1,\omega,\omega^2\}$ be the third roots of unity.
The next construction gives both a determinant bound and uniform
control of all the singular values **on the same matrix**. It also
gives a unitary estimate with a different alphabet, allowing zeros.

**Theorem.** Fix $0<\rho<14/29$. For every sufficiently large
integer $n$ there is a matrix $H$ over $\mu_3$ such that
$$
 \max_i\left|s_i(H)/\sqrt n-1\right|\le n^{-\rho/2},\qquad
 \frac{|\det H|}{n^{n/2}}\ge \exp(-n^{1-\rho}),
 \tag{1}
$$
where $s_i$ are the singular values. There is a unitary $U$ at
that order with
$$
 \max_{i,j}\operatorname{dist}(\sqrt n\,U_{ij},\{0\}\cup\mu_3)
      \le n^{-\rho}. \tag{2}
$$
At most $n^{1-\rho}$ entries in each row and column are close
to zero in (2). We may require the stronger normalization that the
first column of $U$ be exactly $\mathbf1/\sqrt n$.

The scale in (2) is useful when products of coordinates have to
belong to the triangle of third roots after a small contraction.
If zeros are forbidden in (2), see the [other unitary estimate](flat.md).

A tensor product has a size constraint because every group of
coordinates must have the same length. Instead take a simple
bipartite graph. The local lengths are the degrees. A unitary
change of basis on the edges at each left vertex, followed by
one at each right vertex, still gives a unitary. Every entry uses
at most one intermediate edge, so products of third roots are
preserved. Deleting complete bipartite subgraphs adjusts the order
while using only two local lengths on each side.

## 1. Four local lengths

Fix
$$
 15/29<\theta<\min(1-\rho,\,3/5),\qquad
 0<\gamma<\min\{(1-\rho-\theta)/4,\,1/100\}.
$$
Write $Y=n^\theta$, $Z=n/Y$. For large $n$ choose primes
$p,q,p',q'$ all congruent to one modulo three. Put
$$
 P=p+1,\quad Q=q+1,\quad a=p-p',\quad b=q-q'.
$$
We can impose, for a fixed sufficiently large $C$,
$$
 \begin{aligned}
 &P\asymp Y,\quad Q\asymp Z,\qquad
 0\le PQ-n\le C\min(P,QY/Z),\\
 &2CY/Z\le a\le n^\gamma Y/Z,\qquad 2C\le b\le n^\gamma .
 \end{aligned} \tag{3}
$$

Here are details of the simultaneous choice. The
[approximation argument](all-orders.md), Section 1, from above with
both shifts one, gives $\gg Y/\log^2 n$ pairs $(p,q)$ satisfying
the first line of (3). In fact let $h=\lfloor Y/(100Z)\rfloor$
and $u_q=\lfloor n/(q+1)-1\rfloor$. Of the $\gg Z/\log n$
candidate primes $q$ in $[Z,2Z]$, at most $O(Y/(h\log^4 n))$
have no nonexceptional start in $[u_q,u_q+h]$ for intervals of
length $h$, by disjointness and the cited short interval theorem
there. Each of the other $q$ gives $\gg h/\log n$ primes $p$ in
$(u_q,u_q+2h]$ by the weighted lower bound. A given $p$ occurs
for at most one $q$, and a given $q$ for at most $2h$ choices of $p$.

To get $p'$ partition the range $[Y/4,2Y]$ of $p$ into intervals
of length $n^\gamma Y/Z$. Within each interval all but
$O_C(Y/Z)$ primes in the class have a suitable predecessor in
the same interval. Indeed use the first prime of the class in
that interval, excluding only its initial segment of length
$2CY/Z$. This discards $O_C(Yn^{-\gamma})$ pairs. Similarly,
partition $[Z,2Z]$ into intervals of length $n^\gamma$.
Lack of a suitable $q'$ discards $O_C(Zn^{-\gamma})$ choices
of $q$, hence $O_C(Yn^{-\gamma})$ pairs. Some pair remains.
This proves (3).

## 2. A unitary on edges

Set
$$
 l=\left\lfloor\frac{PQ-n}{ab}\right\rfloor,\quad
 N=PQ-lab=n+t,\qquad
 0\le t<ab\le n^{2\gamma}Y/Z .
$$
In the complete bipartite graph on $Q$ left and $P$ right vertices
delete $l$ vertex-disjoint copies of $K_{b,a}$.
This is possible since $lb\le (PQ-n)/a\le Q/2$ and
$la\le (PQ-n)/b\le P/2$. The remaining degrees are $P,P-a$ on
the left and $Q,Q-b$ on the right. Each is one more than a prime
in our chosen class.

On the space with orthonormal basis the $N$ remaining edges,
use the normalized [conference matrix](all-orders.md), Section 3,
of the corresponding degree at each left vertex. Together
these form a unitary block diagonal in the left partition.
Do the same in the right partition. Write $T$ for the product
acting first on the left and then on the right.

Fix an input edge at left vertex $x$ and an output edge at right
vertex $y$. Only the intermediate edge $xy$ can contribute to
this entry of $T$. Thus a nonzero entry has the form
$$
 \frac{\zeta}{\sqrt{(d_x-1)(d_y-1)}},\qquad \zeta\in\mu_3 ,
$$
where $d_x,d_y$ are the two degrees. By (3) the denominator is
$\sqrt n(1+O(n^\gamma/Z))$. Consequently every entry of $\sqrt n T$
is within $O(n^\gamma/Z)$ of zero or a third root. Each row and
column has $O(n^{1+\gamma}/Z)$ zeros because its squared norm
is one before scaling and every nonzero squared modulus is at
most $(1+O(n^\gamma/Z))/n$. Here $t=O(n^{1+\gamma}/Z)$ as well.

## 3. Disposing of the remainder and fixing a column

Write $\eta=n^{2\gamma}/Z$. If $t=0$ use $T$ unchanged.
Otherwise separate any $t$ rows and $t$ columns, writing
$$
 T=\begin{pmatrix} A&B\\ C&D\end{pmatrix}.
$$
Then $\|D\|_{\rm op}=O(t/\sqrt n)=o(1)$. For a diagonal unitary
$W$ of order $t$ the matrix
$$
 A+BW(I-DW)^{-1}C
$$
is unitary by [returning the deleted outputs to the inputs](flat.md).
Here the small remainder lets us keep just the linear term $BWC$.
As in Section 3 of that proof, choose the phases so each entry of
$BWC$ is $O(n^\gamma\sqrt t/n)$. Indeed the coefficient norm
for each entry is $O(\sqrt t/n)$, and a fixed high moment and
the union bound suffice. The rest in each entry is
$O(t^2/n^{3/2})$ by bounding the relevant row of $B$ and column
of $C$ by $O(\sqrt{t/n})$ in Euclidean norm, and using the norm
of $D$. The total scaled cost is
$$
 O\left(n^\gamma\sqrt{t/n}+t^2/n\right)=O(\eta).
$$
The first estimate uses $YZ=n$ and the second uses
$2\gamma+3\theta<2$. Thus the new unitary has the entrywise
estimate with $O(\eta)$ error and at most $O(n\eta)$ exceptions
near zero in each row and column.

Multiply rows by third roots to make the first column $v$
close to $z=\mathbf1/\sqrt n$ on its nonexceptional entries.
Its other entries are $O(\eta/\sqrt n)$. We have $z^*v=1+O(\eta)$,
so multiply this column by a phase $1+O(\eta)$ to make
$c=z^*v$ real and positive. For any other column $g$,
$$
 |z^*g|=|(z-v)^*g|=O(\eta).
$$
Indeed $\|g\|_\infty=O(1/\sqrt n)$ and
$\|z-v\|_1=O(\eta\sqrt n)$. Rotate $v$ to $z$ in their plane,
fixing its orthogonal complement. When $c<1$, the other unit
vector of the plane is $(z-cv)/\sqrt{1-c^2}$. The rotation
changes $g$ by
$$
 -\frac{z+v}{1+c}\ z^*g .
$$
This is also zero when $c=1$. Thus the change costs only
$O(\eta)$ at the scaled entry level. The resulting unitary $U$
satisfies (2), since $\eta=o(n^{-\rho})$.

## 4. Rounding and comparing the two norms

Put $M=\sqrt n\,U/(1+C_0\eta)$ for a sufficiently large
constant $C_0$. All entries lie in $\operatorname{conv}\mu_3$,
since it contains the disk of radius $1/2$ about zero.
Choose the entries of $H$ independently in $\mu_3$ with mean
$M$. The centered entries of $X=H-M$ have modulus at most two,
and variances $v_{ij}=1-|M_{ij}|^2\le1$. Every row and column
variance sum is $O(n\eta)$ by unitarity.

For any fixed positive integer $h$,
$$
 \mathbb E\operatorname{tr}((XX^*)^h)
 \le C_h n(n\eta)^h .
$$
Expand the trace into alternating closed walks on row and column
indices. Independence and centering kill any pattern with an
edge used only once. Every surviving pattern has at most $h$
edges. The expectation for any labeling is bounded in modulus by
$2^{2h}$ times the product of variances over distinct edges.
Keep only a spanning tree of those factors to bound the product
from above. Summing labels from the leaves to the root costs
$O(n\eta)$ per tree edge and $n$ at the root. There are boundedly
many patterns and $n\eta\ge1$, proving the bound.

Choose an outcome no larger than the expectation in trace. For
$h$ fixed with $1/h<1-\theta-2\gamma-\rho$, this gives
$$
 \|H/\sqrt n-U\|_{\rm op}
 \le O_h(n^{1/(2h)}\sqrt\eta)+O(\eta)
 =o(n^{-\rho/2}).
$$
This proves the singular value bound. Write $1+x_i$ for the
eigenvalues of $HH^*/n$. Then $\sum_i x_i=0$ since the entries
of $H$ have modulus one, and $\max_i |x_i|=o(n^{-\rho/2})$.
Consequently
$$
 \log\frac{|\det H|^2}{n^n}
 =\sum_i\log(1+x_i)=-O\left(\sum_i x_i^2\right)
 =o(n^{1-\rho}).
$$
This proves (1).
