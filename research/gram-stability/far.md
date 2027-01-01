# Almost maximal determinants far from every exact matrix

For a ternary matrix $X$ of order $n$ let
$$
 q(X)=\frac{\|XX^*-nI\|_F^2}{2n^2}=\frac{Q(X)}{n^2},
 \qquad r(X)=|\det X|/n^{n/2}.
$$
Distance counts entries, and $\mathcal H_n$ denotes the set
of all ternary Hadamard matrices of order $n$. In particular
minimizing distance to $\mathcal H_n$ allows all row and column
permutations and third-root scalings.

**Theorem.** For every positive integer $a$ and any power $l$ of three, including
one, put $n=18l(4^a+1)$. There exists a ternary matrix $X$
with
$$
\begin{aligned}
 &Q(X)=324l^2 n,\qquad
 r(X)^2=\big((1+36l/n)(1-18l/n)^2\big)^{n/3},\\
 &6ln\le d(X,\mathcal H_n)\le 8ln .
\end{aligned}                                                   \tag{1}
$$
Every ternary matrix $Y$ at distance $t$ from $X$ satisfies
$$
 Q(Y)\ge n(18l-3t/n)_+^2 .                                    \tag{2}
$$
In addition, if $0<t<n-120l$, then $Q(Y)>Q(X)$ and
$|\det Y|<|\det X|$.

In particular, even when exact matrices exist, a determinant
ratio approaching one does not imply distance $O(n)$ to one.
For any $l=o(\sqrt n)$ in (1) the log loss is
$$
 -\log r(X)=162l^2/n+O(l^3/n^2).
$$
Choose $l$ to be a power of three within a factor of three
of $4^a/a$ as $a\to\infty$. Then the loss tends to zero,
while reducing $Q$ by any fixed positive fraction requires
$n^{3/2-o(1)}$ edits. Already $l=1$ gives strict local maxima
of the determinant with $Q$ linear in $n$ at distance at
least $6n$ from the exact set.

## 1. A certificate from row triples

It suffices for (2) that after rephasing and permuting, the
rows split into triples and
$$
 XX^*-nI=18l I_{n/3}\otimes(J_3-I_3).                         \tag{3}
$$
Indeed sum the real parts of the $n$ unordered within-triple
inner products. The initial sum is $18ln$. Each edit affects
only two terms, and in each the real part of a single summand
can decrease by at most $3/2$. The final sum is at least
$18ln-3t$. Cauchy–Schwarz gives (2), hence the lower bound in
(1). The energy and determinant follow from (3) since the
eigenvalues of each error block are $36l,-18l,-18l$.

## 2. The local comparison

Write $A=XX^*-nI$, $B=X^*X-nI$ and $D=Y-X$. Both Gram
errors have minimum eigenvalue $-18l$, and $AX$ has entries
of modulus at most $36l$ by (3). The [energy expansion and
rectangle inequality](separation.md) give
$$
 Q(Y)-Q(X)\ge3t(n-t)-72\sqrt3\,lt-108lt,
$$
positive in the claimed range.

For the determinant, set $e=\max_{i,j}|(nX^{-1}-X^*)_{ij}|$.
In the [determinant on the edits](paths.md), Section 1, replace
$X^*/n$ by $X^{-1}$. The diagonal of the resulting $K$ differs
from $(\rho_i-1)/n$ by at most $\sqrt3 e/n$ and every entry
has modulus at most $\sqrt3(1+e)/n$. Hence
$$
 \frac{|\det Y|^2}{|\det X|^2}
 \le\left(1-\frac{3-2\sqrt3 e}{n}
             +\frac{3t(1+e)^2}{n^2}\right)^t .                  \tag{4}
$$
This argument works for any nonsingular ternary $X$.
Here $nX^{-1}=X^*(I+A/n)^{-1}$ and the maximum absolute
column sum of $A$ is $36l$. A geometric series gives
$e\le x/(1-x)$ with $x=36l/n$. Thus
$$
 \frac{1-2e/\sqrt3}{(1+e)^2}
 \ \ge\ (1-x)(1-x-2x/\sqrt3)>1-120l/n ,
$$
using $x\le 2/5$. This proves strictness by (4).

## 3. Making the triple errors

We first construct $X_1$ at $N=n/l=18w$, $w=4^a+1$.
The idea is to replace one unitary in a sign change by a
rank-one map. The cancellation that keeps different sites
orthogonal needs only a skew-Hermitian identity. We give all
the details of the [sign change](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/992996b846aa3ea257a8e2dfb6f6b4bea576747b/research/asymptotic-borders/sign.md)
needed here.

Write $\omega=\exp(2\pi i/3)$ and $\delta=\omega-\omega^2$.
For $x,y\in\mathbb F_3$ put
$$
 P_{xy}=\omega^{xy},\quad P'_{xy}=\omega^{-xy+2y^2},\quad
 S_{xy}=\omega^{x^2+xy},\quad S'_{xy}=\omega^{-x^2+xy-2y^2}.
$$
All four matrices are ternary Hadamard. The unitary
$U_0=P'P^*/3$ takes $P$ to $P'$ and $S$ to $-S'$, since
$P'^*S'=-P^*S$ by completing the square. For the replacement
take $u_x=\omega^{x^2}$ and $v_x=\omega^{-x^2}$ and put
$$
 U_1=uv^*/\delta .
$$
Then $U_1U_1^*=uu^*$ and $U_1^*U_1=vv^*$. Just as for
$U_0$, both $U_1P$ and $-U_1^*S'$ are ternary, since
$$
 (v^*P)_y=\delta\,\omega^{-y^2},\qquad
 (u^*S')_y=\delta,\qquad \bar\delta=-\delta .
$$

Use the order-six matrix $G$ of third roots with row exponents
$000000,001122,010221,012012,022101,021210$. Distinct rows have
each exponent difference twice. Form $T$ with blocks $G_{ij}S'$
in its first three block rows and $G_{ij}P$ in its last three.
Thus $TT^*=18I$. Use $T_\pm=E_\pm T$ with the two coordinate
projections onto the first and last nine rows. For $b=0,1$ put
$$
 W_b=\begin{pmatrix}0&I_3\otimes U_b\\
             -I_3\otimes U_b^*&0\end{pmatrix},\qquad F_b=W_bT.
$$
Both $F_b$ are ternary. The identities $W_b^*=-W_b$ and
$E_\pm W_b=W_b E_\mp$ imply $T_+ F_b^*+F_b T_-^*=0$.

Let $C$ be a symmetric conference matrix of order $w$ with
zero diagonal, third roots off the diagonal and $CC^*=(w-1)I$.
One obtains it by bordering the array $\chi(x-y)$ over
$\mathbb F_{4^a}$ by ones with zero corner, where $\chi$ is
a multiplicative character of order three extended by zero.
Distinct finite rows before bordering have inner product $-1$
by the substitution $(x-z)/(y-z)$, and each has sum zero.

Take
$$
 X_b=C\otimes T_+ +\bar C\otimes T_-+I_w\otimes F_b .
$$
Every entry belongs to the alphabet. Since $C^*=\bar C$, the
mixed terms cancel by the displayed identity and its adjoint.
Consequently
$$
 X_bX_b^*-NI=18 I_w\otimes(W_bW_b^*-I).
$$
Thus $X_0$ is Hadamard, and the formula for $X_1$ gives (3)
at $l=1$ by rephasing the triples with $u,v$.

Finally $F_0,F_1$ differ in four entries per $3\times3$ block. On the upper half compare $P'$ with $U_1P$, whose
exponent at $x,y$ is $x^2-y^2$. Equality is equivalent to
$x(x+y)=0$, with five solutions. On the lower half compare
$S$ with $-U_1^*S'$ of exponent $-x^2$, giving $x(y-x)=0$
with five solutions. Thus $d(X_0,X_1)=144w=8N$.

For any allowed $l$ use $X=X_1\otimes H_l$, where $H_l$ is
a tensor power of $P$, including $H_1=(1)$. The error (3)
is repeated $l$ times and multiplied by $l$ up to permutation.
The distance from $X_0\otimes H_l$ is $8Nl^2=8ln$, proving
the upper bound and the theorem.
