# A continuous ternary Ehlich bound and its equality case

The bound for ternary matrices at orders $n\equiv2\bmod3$, including
the switch at 26, is [Munemasa and Núñez Ponasso, Theorem 2](https://arxiv.org/pdf/2611.27591).
We give a continuous version with complex entries and a proof using
the cost of projecting one vector onto all the others. We then
address the **factorization** question. Unequal blocks preclude
ternary equality in the four-block range. For equal sizes a pair of
norm tests characterizes exactly when one can realize the required
action on the four block constants. This leaves the action inside
the blocks to construct.

## 1. A problem with a gap in the allowed moduli

Let $G$ be Hermitian positive semidefinite of order $n\ge5$,
with diagonal $n$ and off-diagonal entries satisfying
$$
              G_{ij}=-1\quad\text{or}\quad |G_{ij}|\ge2.       \tag{1}
$$
Put $a=n-2$. For a partition into $r$ nonempty parts of sizes
$s_1,\ldots,s_r$, write
$$
 C(s_1,\ldots,s_r)=aI-J+3\bigoplus_{i=1}^r J_{s_i},
$$
where $J$ has every entry one. Call the partition balanced when
its sizes differ by at most one. Write $F_r$ for the determinant
with balanced sizes. In general the determinant is
$$
 a^{n-r}\prod_i(a+3s_i)
       \left(1-\sum_i\frac{s_i}{a+3s_i}\right).                 \tag{2}
$$
Indeed the block-constant directions have factors $a+3s_i$
before the rank-one subtraction, and the remaining directions
all have factor $a$. The result is positive definite whenever
(2) is positive, since at most one eigenvalue can become
nonpositive in the subtraction.

**Theorem.** The maximum determinant under (1) is
$$
 \begin{cases}
  F_3 & 5\le n\le24,\\
  F_4 & n\ge25.
 \end{cases}                                                    \tag{3}
$$
Every maximizer is the indicated balanced $C$, up to simultaneous
permutation of rows and columns. In particular no phase choices
are necessary in the conclusion. As $n\to\infty$ the maximum
divided by $n^n$ tends to $1029/(256e^2)$.

The [inverse theorem](ehlich-stability.md) shows that every
asymptotically optimal sequence approaches this pattern.
The [quantitative estimate](ehlich-modulus.md) works with the
finite-order gap. For ternary factors the
[isolation theorem](ehlich-isolation.md) rules out nonzero
logarithmic gaps smaller than $c/n$ for an absolute $c>0$.

## 2. The cost of one vector

A maximizer exists by compactness. It is positive definite, since
the balanced three-block test in (2) gives
$$
 F_3=a^{n-2}\big((2n-2)^2-\epsilon_n\big)
 \ge a^{n-2}(2n-3)(2n-1)>4e^{-2}n^n,                           \tag{4}
$$
where $\epsilon_n=0$ for $3\mid n$ and 1 otherwise.
For the strict inequality expand the logarithm of the ratio
of the last two expressions. The coefficient of $n^{-k}$ is
$$
 \frac{2^{k+1}}{k(k+1)}
    -\frac{(3/2)^k+(1/2)^k}{k}.
$$
It vanishes for $k=1$ and is positive thereafter, since
$(k+1)((3/4)^k+(1/4)^k)<2$ at $k=2$ and decreases from there.

Set $M=G/n$ at a maximizer. We first prove
$$
              \operatorname{tr} M^{-1}-n<2.                    \tag{5}
$$
Write the eigenvalues as $1+x_i$ and $f(x)=x-\log(1+x)$.
Since $\sum_i x_i=0$, we have
$$
 \sum_i f(x_i)<2-\log4,\qquad
 \sum_i x_i^2\ge(n-1)/n\ge4/5 .
$$
The latter inequality counts all off-diagonal entries in (1).
The identity
$$
 \frac{f(x)}{x^2}=\int_0^1\frac{t}{1+tx}\,dt
$$
gives a decreasing function, with the value at zero understood
by continuity. In particular a list with sum of squares $b^2$
contributes at least $f(b)$.

If any $x_i=-y\le-7/10$, the total contribution is at least
$$
 f(-y)+f\left(\sqrt{(4/5-y^2)_+}\right).
$$
This increases with $y$ in the indicated range. While the radical
$z$ is positive the derivative is $y/(1-y)-y/(1+z)$. At $7/10$
the value is already greater than $2-\log4$. Hence $x_i>-7/10$
for all $i$. As $(1+x)f(x)/x^2$ increases by the same integral,
$$
 \operatorname{tr} M^{-1}-n=\sum_i\frac{x_i^2}{1+x_i}
 <\frac{(7/10)^2(2-\log4)}{(3/10)f(-7/10)}<2.
$$
For exact numerical margins one may use
$f(-7/10)>0.5039$, $f(0.556)>0.1138$,
$\sqrt{0.31}>0.556$ and $2-\log4<0.614$.
The logarithm bounds follow by summing
$2\sum_{j=0}^{11}u^{2j+1}/(2j+1)$ for $u=(x-1)/(x+1)$
to approximate $\log x$, with error at most
$2|u|^{25}/(25(1-u^2))$.

Let $\tau_i=n-1/(G^{-1})_{ii}$, the squared norm of the
projection of vector $i$ onto all other Gram vectors.
Delete two indices $i,j$, leaving a principal matrix $B$.
Write $u,v$ for the columns from $i,j$ restricted to $B$ and put
$$
 x=u^*B^{-1}u,\quad y=v^*B^{-1}v,\quad c=u^*B^{-1}v.
$$
Then $x\le\tau_i$, $y\le\tau_j$. Keeping $j$ fixed, replace
$u$ by $v$ and $G_{ij}$ by 2, with the conjugate entry adjusted
too. The new projection cost at $i$ is
$$
 y+\frac{(2-y)^2}{n-y}=2+\frac{(y-2)(n-2)}{n-y}.
$$
If $\tau_i\ge2$ and $y<2$, this change strictly increases the
determinant and keeps positive definiteness, by the Schur
complement at $i$. Thus one $\tau_i\ge2$ would force all
$\tau_j\ge2$. Then $\operatorname{tr} M^{-1}-n\ge2n/(n-2)$,
contrary to (5). We have proved **every** $\tau_i<2$.

## 3. Why large entries force identical neighbours

Suppose $|G_{ij}|\ge2$ and label the pair so that $y\le x$.
With $b=\sqrt{xy}<2$, Cauchy gives $|c|\le b$, so
$$
\begin{aligned}
 \det G/\det B
  &=(n-x)(n-y)-|G_{ij}-c|^2\\
  &\le (n-b)^2-(2-b)^2\\
  &\le (n-y)^2-(2-y)^2.
\end{aligned}                                                   \tag{6}
$$
The final quantity is attained by the replacement in §2.
Consequently equality holds throughout. The middle expression
strictly decreases in $b$. Thus $x=y$, $|G_{ij}|=2$ and
$u,v$ are proportional by a unit complex number, with their
relative phase fixed by $G_{ij}$. In particular the large
entries form disjoint cliques. If there is more than one
clique, $u,v$ have a common coordinate $-1$ in another clique.
Hence $u=v$ and $G_{ij}=2$. In a single clique the phases can
be removed by diagonal conjugation, since equality in (6)
makes every triangle product positive. That case gives the
one-block determinant, which we now exclude.

## 4. Optimizing the number of parts

Vary two part sizes $u,v$ at fixed sum, allowing a zero part.
Set $R=\sum s_i/(a+3s_i)$ over all other parts. Up to a positive
factor, (2) becomes
$$
 (1-R)(a+3u)(a+3v)-u(a+3v)-v(a+3u).
$$
The coefficient of $uv$ is $3(1-3R)$. When $R<1/3$ we must
balance the pair. When $R\ge1/3$ we may merge, improving
strictly if $R>1/3$. A zero part has no effect on (2).
In particular one or two parts cannot maximize, since a
nonsingleton could be split with $R<1/3$.

Choose a maximizing partition with fewest parts. It must be
balanced. If $r\ge5$, remove the two smallest parts to form $R$.
The other parts sum to at least $(r-2)n/r$, whence
$$
 R\ge\frac{(r-2)n/r}{a+3\lceil n/r\rceil}
 >\frac{(r-2)n/r}{n+1+3n/r}\ge\frac13 ,
$$
using $(2r-9)n/r\ge1$. Thus $r=3$ or 4. No maximizing
partition can be lost by this choice. Indeed any maximizer
can be merged at ties until all remaining pairs have $R<1/3$.
A balanced three- or four-part maximizer cannot have come from
a tie. Splitting one part in the three-part case leaves two
others whose fractions sum to strictly more than $1/3$.
For $n=3t+j$, $0\le j\le2$, this follows from
$2t/(a+3t)\ge1/3$, with at least one larger part when $j=2$.
For four parts use $3t/(a+3t)>1/3$ with $t=\lfloor n/4\rfloor$.

For completeness put $h=n\bmod4$. By (2) and (4),
$256(F_4-F_3)/a^{n-4}=P_h(n)-256(1-\epsilon_n)a^2$, where
$$
\begin{aligned}
 P_0&=(n^2-24n+32)(5n^2-8n+32),\\
 P_1&=(n-1)(5n^3-123n^2+135n+47),\\
 P_2&=(n-2)^2(n+2)(5n-118),\\
 P_3&=(n+1)(5n^3-133n^2+391n-47).
\end{aligned}
$$
For $5\le n\le23$ the respective $P_h(n)$ are negative by
substitution, and at 24 the difference expression is $-36864$.
At 25 it is $112128$. For $n\ge26$ all coefficients of
$P_h(26+x)-256(24+x)^2$ are positive for each $h$.
This proves (3). In (2) with four balanced parts we have
$s_i/n\to1/4$, giving $e^{-2}(7/4)^4(1-4/7)$ as claimed.

## 5. Ternary equality and the obstruction from unequal sizes

Let $H$ be ternary, $\omega=\exp(2\pi i/3)$, $E=\mathbb Z[\omega]$
and $\pi=1-\omega$. For $3\nmid n$ multiply rows by third roots
so their exponent sums are equal modulo three, possible since
$n$ is invertible modulo three. Do the same with the columns.
This adds a common constant to the row sums of exponents.
As $\omega^b\equiv1-b\pi\bmod\pi^2$ and $(\pi^2)=(3)$,
all entries of both $G=HH^*$ and $K=H^*H$ are $n\bmod3E$.

At $n\equiv1\bmod3$, $n>1$, the [clique theorem](cliques.md)
applied to $G/n$ with threshold $1/n$ gives the Barba bound
$(2n-1)(n-1)^{n-1}$ on $|\det H|^2$, with equality only at
$G=(n-1)I+J$. Indeed 1 is the only unit in $1+3E$.
At $n\equiv2\bmod3$ each off-diagonal entry is in $-1+3E$,
which implies (1) by the triangle inequality. For $n=2$ the
squared bound 3 follows directly and is attained by rows
$(1,1),(1,\omega)$. Otherwise we recover the ternary bound
(3), with three parts through 23 and four from 26 onward.

At equality permute rows and columns independently to get
$G=K=C$ with the same ordered parts. Then $CH=HC$.
In the three-part case $n=3t+2$, the vectors constant on the
parts of sizes $t,t+1,t+1$ with values $(2,-1,-1)$ and $(0,1,-1)$
span simple eigenspaces of $C$ with eigenvalues $2n-3,2n-1$.
Thus $H$ acts on these lines by $\alpha,\beta\in E$, respectively,
since each vector has a unit coordinate. Their norms must be
$2n-3,2n-1$, and $\alpha\equiv\beta\bmod2E$ since the two
vectors agree modulo two.

Now assume $n\ge26$. The image of $C-aI$ is exactly the space
of block constants, since $3I_4-J_4$ is invertible. Both $H$
and $H^*$ preserve this space. Thus every block has constant
row sums and constant column sums. A sum of a fixed number of
third roots determines their three counts, since the only
rational relation is a multiple of $1+\omega+\omega^2=0$.

**It follows that $4\mid n$.** Otherwise two sizes $s,s+1$
occur. Every rectangular block must be constant. Indeed each
symbol count in the whole block is divisible by both dimensions,
which are coprime. One size occurs at least twice. Apply $H$
to a unit vector constant on one part of the opposite size
and zero elsewhere. The two rectangular blocks alone give
squared norm at least $2s(s+1)$, while
$\|H\|^2\le a+3(s+1)$. This contradicts $s\ge6$.

## 6. Solving the four-dimensional part of the construction

Write $n=4s$, so $s\equiv2\bmod3$, $s\ge8$. On the block
constants $H$ acts by the $4\times4$ matrix $B$ of block row
sums. We require
$$
 BB^*=B^*B=(7s-2)I-sJ,\qquad B\mathbf1=c\mathbf1.              \tag{7}
$$
The second identity follows from the first by commutation.
In addition every entry of $B$ must be a sum of $s$ third roots.

**Proposition.** Such a $B$ exists exactly when both $3s-2$ and
$7s-2$ are Eisenstein norms. It can then be realized by ternary
blocks with the specified sums on both sides.

Indeed $|c|^2=3s-2$ and $c\in E$. The restriction of $B$ to the
sum-zero subspace in the basis $e_i-e_4$, $1\le i\le3$, has
entries in $E$, and the norm of its determinant is $(7s-2)^3$.
Hence $7s-2$ is a norm. Here we use the elementary norm criterion
in the Euclidean ring $E$. Each prime $p\equiv2\bmod3$ is inert
and must occur to even exponent. Conversely such primes pair
as squares, 3 is the norm of $\pi$, and primes $p\equiv1\bmod3$
split by taking a greatest common divisor of $p$ and
$\omega-b$ for a nontrivial cube root $b$ modulo $p$.

For the converse take $c,d\in E$ of norms $3s-2,7s-2$ and adjust
the sign of $c$ to get $c\equiv s\bmod\pi$. We may multiply
$d$ by a unit so that $d\equiv c\bmod4E$. For odd $s$ the
two norms agree modulo four. The group of units modulo four
has order 12. The norm to the two units of $\mathbb Z/4$ is
onto by the norm of $\pi$ and the six global units have
distinct images in the kernel. For even $s$, if the two norms
are possible they are multiples of four and agree modulo eight.
Then $c/2,d/2$ are both zero or both nonzero modulo two, so
a unit again suffices as $E/2E$ is the field of four elements.
Put
$$
                 B=dI+\frac{c-d}{4}J .
$$
This gives (7), and every entry is $s\bmod\pi$ since
$d\equiv0\bmod\pi$. For $s\ge24$ every entry $z$ satisfies
$$
 |z|\le(\sqrt{3s-2}+3\sqrt{7s-2})/4\le s/2 .
$$
The three counts $(s+2\operatorname{Re}(z\omega^{-j}))/3$,
$j=0,1,2$, are therefore nonnegative integers, by the
congruence on $z$. They sum to $s$ and realize $z$.

For $8\le s<24$ the tests exclude $8,14,20,23$ by the inert
prime criterion. At $s=17$ use $c=-7$, $d=-3-12\omega$ above.
The diagonal and off-diagonal count triples are $(6,1,10)$
and $(4,8,5)$. At $s=11$ take the circulant $B$ with first row
$$
       (5+3\omega,\ -7-3\omega,\ -3-\omega,\ -1).
$$
Its row norm squared is 64 and its three nontrivial cyclic
correlations are $-11$. The count triples are $(6,4,1)$,
$(0,4,7)$, $(2,4,5)$ and $(3,4,4)$. Finally make each block
circulant with a first row having the indicated counts.

This realizes the action on the constants only. Full equality
also requires a scaled isometry of squared scale $4s-2$ on
the orthogonal complement. The two scalar norm tests by
themselves do not establish this. The [lattice criterion](four-discriminant.md)
expresses exactly what remains using a similarity on a direct sum
of four root lattices. It recovers the ternary alphabet automatically.
