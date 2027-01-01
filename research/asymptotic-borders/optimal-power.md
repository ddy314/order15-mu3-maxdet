# Near-linear energy in shorter intervals of obstructed orders

Let $D_3(n)$ be the maximum determinant modulus over matrices
with entries in $\mu_3=\{1,\omega,\omega^2\}$, $\omega=e^{2\pi i/3}$.
Write $Q(H)=\|HH^*-nI\|_F^2/2$ for an order-$n$ matrix.

**Theorem.** For each $0<\eta<1/14$ and every sufficiently
large $x$ there is an odd multiple of three
$$
 x\le n\le x+O_\eta(x^{1-\eta})
$$
for which no ternary Hadamard matrix exists, yet
$$
 \min_H Q(H)\le n\exp(C\log n/\log\log n),\qquad
 0<1-\frac{D_3(n)}{n^{n/2}}
 \le n^{-1}\exp(C\log n/\log\log n). \tag{1}
$$
Here $C$ is an absolute constant. The exponents of $n$ are best
possible. At **every** sufficiently large
order where equality in the Hadamard bound is impossible, the
minimum energy is $\Omega(n)$ and the deficit is $\Omega(1/n)$.
In particular, over just the obstructed orders,
$$
 \limsup_{\substack{n\to\infty\\BH(n,3)\ \mathrm{absent}}}
 \frac{-\log(1-D_3(n)/n^{n/2})}{\log n}=1 .
$$
The same limsup holds on restricting further to odd multiples of
three. The constructed orders here have many factors of three.
There is no conclusion of this strength yet for $15\bmod18$.
The factor $\exp(C\log n/\log\log n)$ is unbounded. The theorem
gives a near-linear upper bound for the energy in short intervals.
The [weighing matrix construction](linear-energy.md) gives a
linear bound in longer intervals.

## 1. Use two exact orders at once

Suppose $m$ and $M=m+d$, $d>0$, are ternary Hadamard orders.
We construct a ternary matrix $H$ at order
$$
 n=9m+3d=6m+3M
$$
with $Q(H)=O(nd^2)$ whenever $d\le\sqrt n$.

The essential step is to take a direct sum of six copies at
order $m$ and three at order $M$. A three-point change of basis
makes the direct sum flat except at a single corner of order
$3d$. The six small components and three large ones have
different weights relative to the desired normalization.
Their squared singular values differ from $n$ by only $O(d)$.

Take $A\in BH(m,3)$ and split a matrix of the other order as
$$
 \begin{pmatrix} B&C\\ D&E\end{pmatrix}\in BH(M,3)
$$
with $B$ of order $m$. In the large square of order $9m$ index
the block rows by $(i,a)$ and block columns by $(j,b)$, where
$i,j,a,b\in\mathbb F_3$ and each block has side $m$.
Index the last $3d$ rows and columns in groups of $d$ by
$u,v\in\mathbb F_3$, respectively. Put
$$
 \begin{aligned}
 H_{(i,a),(j,b)}&=\omega^{aj-ib}
 \begin{cases}
 B & i=j,\\
 A & i\ne j ,
 \end{cases}\\
 H_{(i,a),v}&=\omega^{ai-iv}C,\qquad
 H_{u,(j,b)}=\omega^{uj-jb}D,\qquad H_{u,v}=E .
 \end{aligned} \tag{2}
$$
These blocks are all ternary.

To compute the Gram, first replace the last block formula by
$3\,\mathbf1_{\{u=v\}} E$, obtaining $H_0$.
Let $F_{aj}=\omega^{aj}/\sqrt3$. On row indices $a,u$ multiply
on the left by $F^*$, and on column indices $b,v$ on the right
by $F$, leaving all other indices alone.

The upper left block with outer indices $i,j$ is now supported
only at row frequency $j$ and column frequency $i$, where it
equals $3B$ or $3A$. Similarly the upper right block in group $i$
is $3C$ at frequency pair $(i,i)$ and zero elsewhere. The lower
left block in group $j$ is $3D$ at $(j,j)$ and zero elsewhere.
The replaced corner is unchanged. After reordering, the whole
matrix is the direct sum claimed above, scaled by three.

Thus $\|H_0\|_{\rm op}=3\sqrt M$ and every Gram eigenvalue is
$9m$ or $9M$. The distances of these values from $n$ are $3d$
and $6d$, respectively. The difference $R=H-H_0$ has Frobenius
norm $\sqrt{18}\,d$ by counting its three diagonal and six
off-diagonal blocks. Therefore
$$
 \|HH^*-nI\|_F
 \le 6d\sqrt n+2\|H_0\|_{\rm op}\|R\|_F+\|R\|_F^2
 =O(d\sqrt n)
$$
when $d\le\sqrt n$. This proves the assertion.

## 2. Forcing the arithmetic obstruction

Take any sufficiently large odd ternary Hadamard order $M$
such that $v_3(M)\ge\tfrac12\log_3 M$. If we need only an
infinite sequence we may simply take $M=3^a$. For the interval
assertion we will use [a quadratic change of basis](odd-orders.md).

By the [uniform existence theorem](inflation.md) take
$e=O(\log M/\log\log M)$, $e\ge1$, such that all positive
multiples of $108^e$ up to $M$ are ternary Hadamard orders.
We have $v_3(M)>3e$ eventually.
By the Chinese remainder theorem choose $D_0$ with
$$
 1\le D_0\le3\cdot4^e,\qquad
 D_0\equiv M/3^{3e}\pmod{4^e},\qquad D_0\equiv2\pmod3 .
$$
Set
$$
 d=3^{3e}D_0,\qquad m=M-d,\qquad n=9M-6d .
$$
Then $d$ is odd, $d\le3\cdot108^e=M^{o(1)}$, and $m$ is a
positive multiple of $108^e$. This supplies both matrices for
(2). The resulting $n$ is odd and
$$
 n/3^{3e+1}=3M/3^{3e}-2D_0\equiv2\pmod3.
$$
Consequently some prime congruent to two modulo three divides
$n$ to odd order. By the [Eisenstein norm obstruction](README.md)
there is no ternary Hadamard matrix of order $n$.

To place these orders just above $x$, apply the
[odd order theorem](odd-orders.md) at $X=(x+\sqrt x)/9$.
This gives such an $M$ in $[X,X+O_\eta(X^{1-\eta})]$.
As $6d=x^{o(1)}<\sqrt x$ eventually, $n=9M-6d$ is in the
claimed interval.

## 3. Why the power cannot be improved

For any ternary matrix $H$ of an obstructed order $n$, write
$$
 T=HH^*-nI,\qquad S=H^*H-nI.
$$
Both matrices are nonzero and $TH=HS$. Passing to $H^*$ if
necessary, let $u\le v$ be their respective numbers of nonzero
rows. The other $n-u$ rows of $H$ form a matrix $Y$ with
$YY^*=nI$ and $YS=0$. Thus $P=I-Y^*Y/n$ is an orthogonal
projection with all diagonal entries $u/n$ and $PS=S$.

On the support of any nonzero column of $S$ the compression of
$P$ has eigenvalue one, so this support has at least $n/u$
elements by the trace. Every nonzero Eisenstein integer has
squared modulus at least one. Hence
$$
 2Q(H)=\|S\|_F^2\ge vn/u\ge n.
$$
This short projection argument suffices for the exponent.

For nonsingular $H$ write $1+x_i$ for the eigenvalues of
$HH^*/n$. Then $\sum_i x_i=0$ and
$$
 -\log\frac{|\det H|^2}{n^n}
 =\sum_i(x_i-\log(1+x_i)),\qquad
 \sum_i x_i^2=2Q(H)/n^2 .
$$
If any $|x_i|\ge1/2$ the log loss is bounded below by a positive
constant. Otherwise it is comparable to $Q(H)/n^2$ by Taylor's
theorem. This proves the lower bound for the deficit, with
singular matrices immediate. For (2), $Q(H)/n^2=O(d^2/n)=o(1)$,
so all $x_i=o(1)$ uniformly and the same comparison gives (1).
