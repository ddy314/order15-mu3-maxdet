# Ternary determinants at obstructed orders and the spacing of exact orders

Let $\omega=\exp(2\pi i/3)$, $\mu_3=\{1,\omega,\omega^2\}$,
and let $D_3(n)$ be the largest absolute determinant of an order-$n$
matrix over $\mu_3$. For such a matrix put

$$
 Q(H)=\sum_{i<j}|(HH^*)_{ij}|^2=\tfrac12\|HH^*-nI\|_F^2.
$$

**A positive lower bound at every order.** We prove
$$
    \inf_{n\ge1}\frac{D_3(n)}{n^{n/2}}>0.
$$
In fact the ratio is $1-O(n^{-1/9+o(1)})$ at every
sufficiently large multiple of $3888$.
The [rectangular construction](uniform-orders.md) varies both
grid dimensions, so that the product selects a usable interval.
A sparse set of cells fixes the residues of all margins.
The remaining cells ensure the exact sums, using a progression
of ternary Hadamard orders. A bounded number of borders handles
every other order. This gives a small constant, with no
expectation of sharpness.

On [almost every multiple of 3888](almost-all-orders.md)
the ratio is $1-O_\epsilon(n^{-1+\epsilon})$ for any fixed
$0<\epsilon<1/3$, with $O_\epsilon(x^{1-\delta_\epsilon})$
exceptions up to $x$, for some $\delta_\epsilon>0$.
This stronger rate uses a [short interval estimate](shifted-products.md)
for products of shifted primes. The uniform result needs only
one nearby prime in a fixed progression at a suitable center.

**Sharp upper limits away from multiples of three.** We obtain
$$
 \limsup_{\substack{n\to\infty\\ n\equiv r\bmod3}}
 \frac{D_3(n)}{n^{n/2}}=
 \begin{cases}
   \sqrt{2/e} & r=1,\\
   \sqrt{1029}/(16e)&r=2 .
 \end{cases}
$$
Both constants are attained asymptotically along sequences
with consecutive ratios tending to one. Convergence over the
entire residue classes remains open.

For $r=1$ the [Barba limit](barba-limit.md) starts with a
[54-point matrix](barba-seed.md) having one large singular
value and thirteen missing directions. Each diagonal correction
is separated into differences of matrices with a common
skew-Hermitian relation. A sequence of affine planes makes the
corresponding Gram cross terms vanish on nearly all directions.
For every $\epsilon>0$ the upper ratio is reached to within
$O_\epsilon(x^{-\rho})$ at some order $n\equiv1\bmod3$ in
$[x,x+O_\epsilon(x^{61/80+\epsilon})]$ for every large $x$,
where $\rho=\rho(\epsilon)>0$.

For $r=2$ the upper bound is due to
[Munemasa and Núñez Ponasso](https://arxiv.org/pdf/2611.27591).
Our [construction with four groups](four-block-limit.md) gives
$|\det H|^2=(1029/256)(n-2)^n$ for every $n=12q^2+2$ with $q$
a power of three at least 27. The proof constructs a
singular matrix of order twelve with two prescribed ternary
null vectors. Expressing it as a sum of ternary Hadamard
matrices lets us enlarge it while preserving exactly the
six distinguished directions. Two rows and columns complete
the construction. The [two-plane construction](four-dense.md)
reaches the same constant to within $O(x^{-1/2})$ at some
order $n\equiv2\bmod3$ in $[x,x+O(x^{61/80})]$ for every
large $x$.

**Sharp rate at obstructed multiples of three.** Among orders $n$ for which equality in the
Hadamard bound is impossible, let $\Delta_n=1-D_3(n)/n^{n/2}$.
Then
$$
 0<\liminf_{\substack{n\to\infty\\BH(n,3)\ \mathrm{absent}}}
 n\Delta_n<\infty .
$$
This remains true on restricting to odd multiples of three.
The [linear energy construction](linear-energy.md) proves
$\min_H Q(H)=\Theta(n)$ and $\Delta_n=\Theta(1/n)$ at
$n=27\cdot3^a+18$, $a\ge1$. A projection argument gives the
lower bounds at every obstructed order. For the upper bounds,
apply a three-point Fourier change of basis to a direct sum of
Hadamard and weighing matrices. Only a corner of order 18 needs
to be replaced. [Rotating a column group](border-rotation.md)
gives $Q=189n-2430$ and deficit $189/(2n)+O(n^{-2})$.

Here is how the results depend on the choice of orders.

* **Intervals of orders.** The same linear energy bound holds
  at some obstructed odd order in every interval
  $[x,x+O(x/(\log x)^\kappa)]$ for some $\kappa>0$ and large $x$.
  Using [two exact orders](optimal-power.md), we get
  $\Delta_n=n^{-1+o(1)}$ and least energy $n^{1+o(1)}$
  in the shorter intervals $[x,x+O_\eta(x^{1-\eta})]$ for
  $0<\eta<1/14$, using the [odd order theorem](odd-orders.md).
* **An exact enlargement theorem.** For every positive integer $m$
  there is a ternary Hadamard matrix of order $m108^e$ with
  $e=O(\log m/\log\log m)$ as $m$ grows. The
  [proof by complementary sequences](inflation.md) uses a
  [local sign identity](sign.md). In particular the gaps between
  consecutive exact orders near $x$ are $x^{o(1)}$.
  The [all-orders consequences](all-orders.md) concern arbitrary
  integers, including those where equality is impossible.
* **The class of orders 15 and 51.** The construction below has
  determinant ratio tending to one, with deficit $O(n^{-1/2})$.
  Section 4 gives such orders with vanishing relative gaps.
  Both direct sum constructions use orders divisible by nine.
  The optimal rate within $15\bmod18$ remains open.

**Theorem.** Take $q=2^{2r+1}$ for any integer $r\ge0$ and
$n=3(q^2+1)$. Then $n\equiv15\bmod18$, no $BH(n,3)$ exists,
and there is a ternary matrix $H$ with

$$
\begin{aligned}
 Q(H)&=27(q^2+1)+45q^2(q-1),\\
 \frac{|\det H|^2}{n^n}
 &=\frac{(1+3/q^2)^{(q-1)^2+2}(1+1/q^2+1/q^4)^{q-1}}
         {(1+1/q^2)^{3(q^2+1)}} .
\end{aligned}
$$

In particular
$$
 0<1-\frac{D_3(n)}{n^{n/2}}\le\frac{5}{2q}+O(q^{-2}),
 \qquad
 \limsup_{\substack{n\to\infty\\ n\equiv15\bmod18}}
 \frac{D_3(n)}{n^{n/2}}=1 .
$$

At sufficiently large orders in this sequence, (3) below also
[maximizes the absolute determinant and minimizes the energy](spread-obstruction.md)
among matrices with one common off-diagonal block per direction
in the affine plane, even with a free diagonal and border.

This is the residue class of the [repository paper, §4](../../paper/paper.tex).
The construction needs no assumption on the existence of balanced
weighing matrices. A second construction in §4 gives vanishing relative gaps
within this same residue class. The two questions in
[Problem 7 of the survey](https://arxiv.org/pdf/2610.27175v3#page=11)
concern real sign matrices and different normalizations.

To see the obstruction, $q$ is even and $q^2+1\equiv2\bmod3$.
Hence $n$ is odd with $n/3\equiv2\bmod3$, and some prime
$p\equiv2\bmod3$ occurs to odd multiplicity in $n^n$. Every nonzero
Eisenstein norm $a^2-ab+b^2$ has even valuation at $p$. Indeed,
divisibility forces $p\mid a,b$, since otherwise there would be
a nontrivial cube root of unity modulo $p$. Thus no ternary
determinant can have squared modulus $n^n$.

## 1. The calculation that suggests the construction

Use points of the affine plane $\mathbb F_q^2$ to index blocks of
size three. For each of the $q+1$ directions $s$ let $B_s$ be the
zero-one matrix of the relation that two points lie on the same
line of direction $s$, including the diagonal. Write $N=q^2$.
Counting lines and their intersections gives

$$
 B_s^2=qB_s,\qquad B_sB_t=J_N\ (s\ne t),\qquad
 \sum_s B_s=qI_N+J_N .
$$

Suppose the order-three ternary matrices $T_s$ satisfy
$T_sT_s^*=3I_3$ and $\sum_s T_s=0$. Then
$$
 M=\sum_s B_s\otimes T_s,\qquad
 MM^*=3(q^2 I_N-J_N)\otimes I_3. \tag{1}
$$

Indeed the diagonal products contribute
$3q(qI_N+J_N)\otimes I_3$ and the remaining terms contribute
$-3(q+1)J_N\otimes I_3$. Every off-diagonal block of $M$ is just
$T_s$ for the direction of the difference. Its diagonal blocks
vanish, and it annihilates the space of constant block vectors.

Thus three extra columns with the same orthogonal block at every
point exactly fill the missing directions in (1). For the diagonal
holes use $J=J_3$. Now the only new off-diagonal error between
points in direction $s$ is

$$
 L_s=T_sJ+JT_s^*. \tag{2}
$$

It vanishes whenever all row sums of $T_s$ equal the same purely
imaginary number. This is how we choose the blocks.

## 2. Selecting and bordering the blocks

Let $\delta=\omega-\omega^2$, let $P$ cyclically permute three
coordinates, and put

$$
 R=I_3+\omega(J-I_3),\qquad D=\operatorname{diag}(\omega,\omega,\omega^2).
$$

We have $RR^*=3I_3$ and $R\mathbf1=\delta\mathbf1$.
Since $q\equiv2\bmod6$, write $q+1=6a+3$. Assign to the directions
in any order $a$ copies of the following six blocks

$$
 RP^j,\quad\overline R P^j\qquad (j=0,1,2),
$$

and one copy of the three blocks

$$
 R,\quad DR,\quad D^*R .
$$

Each sextet sums to zero since $I_3+P+P^2=J$ and the two row sums
are opposite. The last three sum to zero since $I_3+D+D^*=0$.
All blocks are ternary Hadamard. Only the last two can contribute
to (2).

With $\mathbf1_N$ the column of $N$ ones, set

$$
 H=\begin{pmatrix}
 M+I_N\otimes J&\mathbf1_N\otimes\overline R\\
 \mathbf1_N^T\otimes R^*&J
 \end{pmatrix}. \tag{3}
$$

Every entry belongs to $\mu_3$. The upper right block of $HH^*$
vanishes by $M(\mathbf1_N\otimes R)=0$ and
$JR+\overline R J=0$. By (1) each of the $N+1$ diagonal blocks
of $HH^*-nI$ equals $3(J-I_3)$, contributing 27 to $Q(H)$.
For any $T=T_s$ put $u=T\mathbf1$, $z=\mathbf1^*u$.
Since $\|u\|^2=9$, (2) gives

$$
 \|L_s\|_F^2=6\|u\|^2+2\operatorname{Re}(z^2).
$$

For $DR,D^*R$ the numbers $z$ are $\delta(2\omega+\omega^2)$
and $\delta(2\omega^2+\omega)$. They have modulus three and real
parts $-3/2,3/2$, respectively. Hence each exceptional direction
has $\|L_s\|_F^2=45$. Each contains $q^2(q-1)/2$ unordered pairs of
distinct points. This proves the energy formula.

## 3. The exact determinant

For each direction take the space of functions on points that are
constant on each parallel line of that direction and have total
sum zero. Its dimension is $q-1$. On it $B_s$ acts by $q$ for
the given direction and by zero for all others. These mutually
orthogonal spaces and the constant functions exhaust all $q^2$
dimensions.

Consequently (3) acts by $qT_s+J$ on $q-1$ copies for each $s$.
Using $T_s^{-1}=T_s^*/3$, the determinant lemma gives

$$
 |\det(qT_s+J)|^2=(3q^2)^3\left|1+\frac{\bar z}{3q}\right|^2.
$$

The second factor is $1+3/q^2$ for an ordinary direction and
$1\pm1/q+1/q^2$ for the two exceptional directions. On the
normalized constant functions and the three border coordinates,
(3) acts by
$$
 \begin{pmatrix}J&q\overline R\\ qR^*&J\end{pmatrix}.
$$
Its Gram matrix has two diagonal blocks $3q^2I_3+3J$ and zero
off-diagonal blocks. Thus it contributes
$(3q^2)^6(1+3/q^2)^2$ to the squared determinant.

There are $(q-1)^2$ ordinary three-dimensional summands and $q-1$
pairs of exceptional ones. Multiplication proves the stated formula.
Taking logarithms, the three contributions to the log of the
squared ratio are
$$
 3-6/q+O(q^{-2}),\qquad 1/q+O(q^{-2}),\qquad -3+O(q^{-2}).
$$
Hence the determinant ratio of (3) is $1-5/(2q)+O(q^{-2})$.

## 4. Vanishing relative gaps in the same residue class

**Theorem.** For every sufficiently large real $x$ one can choose
$x\le n\le x+O(x^{61/80})$ with $n\equiv15\bmod18$ such that
$$
 0<1-D_3(n)/n^{n/2}=O(x^{-1/2}).
$$

In the first construction the order of the plane must be even.
To use odd primes, the [inverse theorem](spread-obstruction.md)
suggests allowing a nonzero sum of the direction matrices.
It has to be a scaled partial isometry, with the missing dimensions
filled by the border. The [finite criterion](criterion.md) gives
necessary and sufficient conditions on the small matrices, including
how to write the partial isometry as a sum of direction matrices.

The [second construction and proof](dense.md) use a function supported
on seven points of the ternary cube. Its Fourier transform has exactly
six zeros and constant modulus elsewhere. Those six characters specify
the border. This gives the claimed estimate at $n=27q^2+6$ for
every odd prime power $q\equiv2\bmod3$ with $q+1\ge1884$.
The resulting gaps have relative size $O(x^{-19/80})$. For the
intervening orders we obtain the different bounds in Section 6.

## 5. Why change the core?

An [intact Hadamard core](fixed-core.md) with a fixed border of
width $d$ costs a factor asymptotic to $e^{-d/2}$ along the Fourier
orders considered there. Even if changes within an arbitrary ternary
Hadamard core of order $m$ are allowed, a ratio tending to one
requires at least $(\sqrt{d/3}-o(1))m\log m$ such changes by
[the tail inequality](core-edits.md).

In (1) the three missing dimensions are prescribed from the start.
The border fills them exactly. The [obstruction for this family](spread-obstruction.md)
explains why some directional error remains and which hypotheses
one would have to change to remove it.

The [rank and scale bounds](rank-and-scale.md) give a second
obstruction. If one adds or deletes a fixed positive number of
coordinates, a correction of rank $\omega(\sqrt n)$ is required to
reach $Q=o(n^{3/2})$. In the finite criterion with $0<h<b$, the
energy is $\Omega(n^{3/2})$ even when the block sizes grow.

[The direct sum](optimal-power.md) avoids these two constraints.
Six components have one order and three have another. Even before
the small corner is filled, the Gram error is spread across every
singular direction.

## 6. Uniform estimates over all orders

Write $L(n)=\exp(C\log n/\log\log n)$ with a sufficiently large
absolute constant $C$. The [uniform existence theorem](inflation.md)
bounds the distances to exact orders on either side of $n$ by $L(n)$.
This has the following applications.

* A [correlated border](all-orders.md) gives
  $\log(n^{n/2}/D_3(n))\le L(n)$ for every sufficiently large $n$.
* For every fixed $0<\alpha<1/2$ and every sufficiently large $n$,
  the [unitary construction](flat.md) produces a unitary $U$ with
  each entry of $\sqrt n U$ within $n^{-\alpha}$ of a third root.
  It also gives a ternary $H$ with
  $\|H/\sqrt n-U\|_{\rm op}\le n^{-\alpha/2}$.
  In particular the best possible condition number tends to one.
* A [construction by chains of rectangles](chains.md) achieves
  both a log loss at most $\exp(O_c(\log n/\log\log n))$ and
  singular values within $\exp(-c\log n/\log\log n)$ of one
  after normalization **on the same matrix**, for any fixed $c>0$.

For the determinant alone, [rectangular grids](uniform-orders.md)
give the stronger log loss $O(1)$ at every order. On the
multiples of $3888$ they also make the normalized singular
values uniformly $1+O(n^{-1/18+o(1)})$ on the same matrix.
