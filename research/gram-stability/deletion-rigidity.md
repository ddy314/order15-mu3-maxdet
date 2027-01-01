# Recovering randomly deleted orthogonal rows

Let $B$ consist of $n-k$ mutually orthogonal rows of length $n$
over $\mu_3=\{1,\omega,\omega^2\}$, where $\omega=\exp(2\pi i/3)$.
For any such array $A$ of width $n$, put
$$
 \mathcal E(A)=\{w\in\mu_3^n:wA^*=0\}.
$$
This is the set of individual ternary rows that can be adjoined.
In particular $B$ is maximal under adjoining rows exactly when
$\mathcal E(B)$ is empty.

**Theorem.** Assume $3\mid n$ and $0\le k<n$. Delete a uniformly
random set $T$ of $t$ rows, $1\le t\le n-k$, leaving $B_{\bar T}$.
Write $b_i$ for the rows of $B$ and let $s$ be the number of distinct
columns of $R=nI-B^*B$. Then
$$
 \mathcal E(B_{\bar T})=\mathcal E(B)\ \cup\
                   \bigcup_{i\in T}\mu_3 b_i                    \tag{1}
$$
with probability $1-o(1)$ whenever $t^3s=o(n)$. This condition can
be checked using only $k$ via
$$
 s\le \binom{2k+\lfloor4k/3\rfloor}{\lfloor4k/3\rfloor}
    \le 2^{10k/3}.                                              \tag{2}
$$

Thus for $k=o(\log n)$ and any fixed $0<\epsilon<1/3$, one can
delete $\lfloor n^{1/3-\epsilon}\rfloor$ random rows with the same
conclusion. If $B$ was maximal, with probability tending to one
the retained rows determine all the missing rows up to order
and multiplication of individual rows by third roots. Indeed
(1) lists every possible new row, and two on the same line cannot
both be adjoined. More generally the conclusion holds simultaneously
for all subsets of a successful deletion set, since restoring a row
rules out precisely its own line among the candidates in (1).

For full matrices a [classification in the critical window](critical-deletions.md)
counts all completions and gives the limiting recovery probability.

The argument supplies a certificate for a given deletion, using
only the restrictions of the deleted rows to one class of equal
complementary columns. We first give this test, then quantify its
success probability.

## 1. A deterministic test

Suppose $J$ is any set of $m$ indices with equal columns of $R$.
Every row $u$ with $uB^*=0$ is constant on $J$, since $uR=nu$.
Order the deleted rows as $b_{r_1},\ldots,b_{r_t}$ and set
$$
 z_0(j)=1,\qquad z_i(j)=B_{r_i j}\quad(1\le i\le t,\ j\in J).
$$
The key feature of the ternary alphabet is $w^2=\overline w$
on each entry. This relates a short list of linear characters to
a longer list of products. We will only need to compare these two
lists across each other.

Define two matrices with $m$ rows and respectively $d=t+1$ and
$e=\binom{t+1}2$ columns. Their columns on $J$ are
$$
 Y=(\overline z_i)_{0\le i\le t},\qquad
 Z=(z_i z_h)_{0\le i<h\le t}.
$$
The symbols here are sampled from two disjoint lists of distinct
characters on $\mu_3^t$. Indeed the first list has the constant
and the inverse coordinate characters. The second has the
coordinate characters and products of two distinct coordinates.

**Test.** Equation (1) holds if
$$
 \|Y^*Y/m-I\|_{\rm op}\le 1/10,\qquad
 \|Y^*Z/m\|_{\rm op}\le 1/10 .                                  \tag{3}
$$

To prove this, decompose any $w\in\mathcal E(B_{\bar T})$ as
$$
 w=u+\sum_{i=1}^t a_i b_{r_i},\qquad uB^*=0 .
$$
On $J$ the row $u$ is constant, say $a_0$, so there $w=\sum_{i=0}^t a_i z_i$.
By the first bound of (3), applied to the conjugate of this last
identity, $\sum_i |a_i|^2\le10/9$. Squaring the identity and using
$w^2=\overline w$ and $z_i^2=\overline z_i$ gives
$$
 Yb=Zc,\qquad b_i=\overline a_i-a_i^2,\qquad c_{ih}=2a_i a_h
 \quad(i<h).
$$
Multiplication by $Y^*/m$ and (3) imply $9\|b\|\le\|c\|$.

Choose an index $j$ where $|a_j|$ is largest and put
$L^2=\sum_{i\ne j}|a_i|^2$. For each $i\ne j$ we have
$|a_i|\le\sqrt{5/9}<3/4$, whence $|b_i|\ge |a_i|/4$.
Every pair $i<h$ uses at least one index other than $j$, so
$$
 \|b\|\ge L/4,\qquad
 \|c\|^2\le 4L^2\sum_i|a_i|^2\le (40/9)L^2 .
$$
Since $9/4>\sqrt{40/9}$ we must have $L=0$. If the only nonzero
coefficient is $a_0$, the row belongs to $\mathcal E(B)$.
Otherwise the unique nonzero coefficient has modulus one by
restriction to $J$, and $\|w\|^2=\|u\|^2+n\sum_{i=1}^t|a_i|^2=n$
forces $u=0$. This makes $w$ a third-root multiple of a deleted row.
The reverse inclusion in (1) is immediate.

## 2. Probability of passing the test

Put $N=n-k$. For a fixed $J$ as above the probability that (3)
fails is at most
$$
 \frac{100(d(d-1)+de)}{\prod_{i=0}^{t-1}(1-i/N)}
 \left(\frac1m+\frac{k}{N}\right).                            \tag{4}
$$
For this estimate first draw $r_1,\ldots,r_t$ independently
and uniformly with replacement. Whenever $j,l$ are distinct
indices in $J$ we have $R_{jl}=k$ by equality of the columns
and the value on the diagonal. Thus
$$
 \mathbb E\!\left[B_{r_i j}\overline{B_{r_i l}}\right]=-k/N .
$$
For every nontrivial character $\psi$ of $\mu_3^t$ it follows that
$$
 \left|\mathbb E\!\left[\psi(z(j))\overline{\psi(z(l))}\right]\right|
 \le k/N,\qquad z(j)=(z_1(j),\ldots,z_t(j)).
$$
Indeed, there is at least one nonconstant factor, whose expectation
is the preceding value or its conjugate. The other independent
factors have expectations of modulus at most one.

Every off-diagonal entry of $Y^*Y/m$ and every entry of $Y^*Z/m$
is an average of values of a nontrivial character. Expanding its
squared modulus and separating the $m$ diagonal terms from the
$m(m-1)$ others gives an expectation at most $1/m+k/N$.
The diagonal of $Y^*Y/m$ is one, so
$$
 \mathbb E\left(\|Y^*Y/m-I\|_F^2+\|Y^*Z/m\|_F^2\right)
 \le (d(d-1)+de)(1/m+k/N).
$$
Failure of (3) requires this sum of squares to exceed $1/100$.
Conditioning on all sampled row indices being distinct now
gives (4), since the conditioning event has probability
$\prod_{i=0}^{t-1}(1-i/N)$ and produces the uniform deletion law.

Take $J$ to be a largest class, so $m\ge n/s$. Since $R$ has
rank $k$, we have $s\ge k$. Thus $t^3s=o(n)$ implies $N\sim n$,
$t^2/N=o(1)$ and $(d(d-1)+de)(1/m+k/N)=o(1)$. The probability
of any repeated sample is at most $\binom t2/N$, so the denominator
in (4) tends to one. This proves the probability assertion.

## 3. How many complementary columns are possible?

By orthogonality $R^2=nR$ and $R$ is positive semidefinite of
rank $k$ with diagonal $k$. Realize it as the Gram matrix of
vectors $v_j\in\mathbb C^k$, each of squared norm $k$. Equality
of vectors is equivalent to equality of columns of $R$ because
the vectors span.

For two indices $i\ne j$ let $a$ count the rows of $B$ whose
entries in these columns agree. The real part of a nonidentity
third root is $-1/2$, hence
$$
 \frac23\left(k-\operatorname{Re}\langle v_i,v_j\rangle\right)
 =k-\frac n3+a .
$$
This is an integer in $[0,4k/3]$, equal to zero exactly when
$v_i=v_j$. Write $b=\lfloor4k/3\rfloor$. For each distinct
vector $v$ in the family the real polynomial
$$
 p_v(y)=\prod_{a=1}^b
 \left(1-\frac{2(k-\operatorname{Re}\langle v,y\rangle)}{3a}\right)
$$
is one at $v$ and zero at every other distinct vector. These
polynomials are therefore linearly independent. Their degrees
are at most $b$ in the $2k$ real coordinates of $y$, giving
(2) by counting monomials.

Finally if $k=o(\log n)$ then (2) yields $s=n^{o(1)}$, which proves
the stated range of deletions.

## 4. The exponent is sharp

Even when $s=1$, (1) can fail with probability tending to one
if $t/n^{1/3}\to\infty$. Let $n=3^a$ and take the Fourier rows
$$
 f_b(x)=\omega^{b\cdot x},\qquad b,x\in\mathbb F_3^a .
$$
One can use all rows ($k=0$) or omit $f_0$ ($k=1$). In either
case $R$ has identical columns.

If the deleted indices contain an affine line
$b+\mathbb F_3 v$, $v\ne0$, their span contains the ternary row
$$
 g(x)=\omega^{b\cdot x+(v\cdot x)^2}.
$$
Indeed Fourier expansion of $u\mapsto\omega^{u^2}$ on $\mathbb F_3$
uses all three frequencies. It is not a multiple of a single
character, and each of its three coefficients is nonzero since
$\sum_u\omega^{u^2+hu}=(1+2\omega)\omega^{-h^2}$.
Thus $g$ is orthogonal to the retained rows and belongs to neither
part of the right side of (1). Replacing the three deleted Fourier
rows on this line by their products with the common quadratic phase
also gives a different mutually orthogonal triple spanning the same
space. Consequently recovery of the set itself fails.

To estimate the probability, there are $n(n-1)/6$ affine lines,
since two points determine one line and each line contains three
pairs. In the case $k=1$ discard the $(n-1)/2$ lines through zero.
Write $L$ for the number of remaining lines fully contained in the
random deletion set. For $t\to\infty$,
$$
 \mathbb E L\sim \frac{t^3}{6n},\qquad
 \operatorname{Var}L\le\mathbb E L+O(t^5/n^2).
$$
For the first estimate a prescribed triple is deleted with probability
$t(t-1)(t-2)/(N(N-1)(N-2))$. For the second, indicators for disjoint
lines have nonpositive covariance by sampling without replacement.
Two distinct intersecting lines use five points and there are
$O(n^3)$ such pairs by choosing the intersection and the two
directions. The probability of deleting all five points is at most
$(t/N)^5$.

If $t/n^{1/3}\to\infty$ these estimates give
$\operatorname{Var}L=o((\mathbb E L)^2)$, so a line is present
with probability tending to one. Even when $t\sim c n^{1/3}$ for
a fixed $c>0$, Cauchy–Schwarz gives
$\liminf\Pr(L>0)\ge c^3/(6+c^3)$.
