# The determinant cost of keeping a Butson core

Can one approach the Hadamard bound by adding a fixed number of rows and
columns to a ternary Hadamard matrix? Along $m=9^t$ the best possible
fraction tends to **$e^{-d/2}$** for a border of width $d$. At order 15
the finite upper bound already rules out a $BH(9,3)$ submatrix in every
maximizer.

This tests one construction strategy for the third-root setting of the
[repository paper](../../paper/paper.tex). [The survey, §§5.2–5.3](https://arxiv.org/pdf/2610.27175v3)
discusses maximal determinants and Butson matrices. Its Problem 7 concerns
real sign matrices normalized by the Ehlich or Ehlich–Wojtas bounds.
Here the entries are in $\mu_3=\{1,\omega,\omega^2\}$, with
$\omega=e^{2\pi i/3}$, and we normalize by $n^{n/2}$.

## Restricted extremal problem

Let $t\ge1$, $m=9^t$, $1\le d\le m$, $n=m+d$. Let $R(m,d)$ be the maximum
of $|\det H|/n^{n/2}$ over ternary matrices containing an $m\times m$
submatrix $F$ with $FF^*=mI$. The selected rows and columns may be
arbitrary. Then

$$
(1+d/m)^{-n/2}(1+d/\sqrt m)
\ \le\ R(m,d)\ \le\
(1+d/m)^{-n/2}(1+\sqrt{d/m})^d .
$$

For $d=1$ this determines the restricted maximum exactly. For any fixed
$d$, both sides converge to $e^{-d/2}$ as $t\to\infty$.

**Upper bound.** Permute the chosen rows and columns first, writing

$$
H=\begin{pmatrix}F&B\\ C&D\end{pmatrix},
\qquad S=D-CF^{-1}B.
$$

By the Schur complement $|\det H|=m^{m/2}|\det S|$. Denote the sum of
singular values by $\|\cdot\|_*$ and the Frobenius norm by $\|\cdot\|_F$.
Cauchy–Schwarz gives $\|D\|_*\le\sqrt d\,\|D\|_F=d\sqrt d$.
Also $\|XY\|_*\le\|X\|_F\|Y\|_F$ by writing $XY$ as a sum of outer
products and applying Cauchy–Schwarz. As $\sqrt m F^{-1}$ is unitary,

$$
\|S\|_*\le d\sqrt d+\|C\|_F\|F^{-1}B\|_F
=d\sqrt d+d\sqrt m.
$$

The arithmetic-geometric mean inequality applied to the $d$ singular values
gives $|\det S|\le(\sqrt m+\sqrt d)^d$. Division by $n^{n/2}$ gives the
claimed bound.

**Lower bound.** Index the Fourier matrix $F_{xy}=\omega^{x\cdot y}$
by $x,y\in\mathbb F_3^{2t}$. Orthogonality of characters gives $FF^*=mI$.
Choose $d$ distinct labels $a$ from this space and put

$$
Q(x)=(-1)^{t+1}x_1^2+\sum_{j=2}^{2t} x_j^2,\qquad
B_{xa}=\omega^{Q(x)+a\cdot x},\qquad V_{ya}=\omega^{-Q(y-a)}.
$$

For either sign $s=\pm1$ and $b\in\mathbb F_3$, completing the square gives

$$
\sum_{u\in\mathbb F_3}\omega^{su^2+bu}
=\omega^{-sb^2}(1+2\omega^s)
=\omega^{-sb^2}s\,i\sqrt3 .
$$

In the product over coordinates the scalar is
$(-1)^{t+1}(i\sqrt3)^{2t}=-\sqrt m$, so $F^*B=-\sqrt m\,V$.
Distinct columns of $V$ are orthogonal because the difference of their
quadratic phases is a nonconstant affine linear form. Thus $V^*V=mI$.
Set $C=V^*$ and $D=J_d$ (all ones). Then $CF^{-1}B=-\sqrt m\,I_d$
and $\det S=m^{d/2}(1+d/\sqrt m)$, proving the lower bound.

## Orders where equality in Hadamard's bound is impossible

* For $d=1,2$, no two length-$n$ ternary rows are orthogonal. A zero sum
  of third roots requires equal multiplicities, hence $3\mid n$.
* For $d=6$, $n\equiv15\pmod{18}$ and $n/3\equiv2\pmod3$. Some prime
  $p\equiv2\pmod3$ divides $n$ to odd multiplicity. Since $n$ is odd,
  $n^n$ cannot be an Eisenstein norm. Indeed $p\mid a^2-ab+b^2$ forces
  $p\mid a,b$, since otherwise there would be a nontrivial cube root of
  unity modulo $p$. Hence $|\det H|^2=n^n$ is impossible, as in §1 of
  the repository paper.

At $m=9,d=6$, the upper bound gives $|\det H|\le9^{9/2}(3+\sqrt6)^6$.
Use $\sqrt6<49/20$ and square to compare with the exact maximum from
Theorem 1 of the paper. The integer check is

$$
9^9\cdot109^{12}<20^{12}\cdot 2^{22}3^{20}\cdot19.
$$

In normalized units the restricted upper bound is about $0.779008$,
whereas the unrestricted maximum is about $0.796590$. Preserving an exact
core therefore loses even at this small order. The construction supplies
an unrestricted lower bound along these sequences, but the upper bound
requires the core. The unrestricted asymptotics remain a separate question.
A next test is to allow changes inside the core and measure how many are
needed to beat the fixed-border bound.

## Reproduction

Run with Python 3 and assertions enabled from the repository root.

~~~sh
python research/asymptotic-borders/borders.py
~~~

The script checks the order-15 comparison with integers. For $m=9,81$
it verifies $F^*B$ and $V^*V$ exactly in the basis $(1,\omega)$ with six
labels, which also checks every prefix of those labels. The printed table
evaluates the formulas in floating point. Large orders in that table do
not require building the corresponding matrices.
