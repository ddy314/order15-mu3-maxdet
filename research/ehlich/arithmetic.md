# The two norm equations behind the seven groups

We study the seven equal groups in the [Ehlich problem](README.md).
The arithmetic restrictions on the order go back to Cohn and
Tamura, as recalled in [the survey, Section 5.2](https://arxiv.org/pdf/2610.27175v3#page=11).
For the quadratic form obstruction in Hilbert symbols see
[Theorem 49 of these lectures](https://riccota2023.math.uniri.hr/wp-content/uploads/2023/07/L2_HasseMinkowski-Jun23.pdf#page=19).
Here we give a constructive description, including what can be
prescribed **simultaneously** at finitely many primes.

Let $m\ge13$, $m\equiv1\bmod4$, and suppose $r=\sqrt{4m-3}$ is an
integer. Put

$$
n=7m,\quad p=(7m-3)/4,\quad d=p+m,\quad
k=(7m-r)/2,\quad \lambda=k-p-1.
$$

The letter $p$ need not denote a prime. Let $H$ contain the seven
group indicators, $K=HH^T$ and $L=\ker H^T$ over the integers.
The two-sided equations for the incidence matrix are

$$
AA^T=A^TA=pI+K+\lambda J,\qquad
A\mathbf1=A^T\mathbf1=k\mathbf1. \tag{1}
$$

Their sign version for $J-2A$ has Gram $4pI+4K-J$ and line sum $r$.
An integral solution of (1) is automatically binary since the sum
and squared length of each column are both $k$.

**Theorem.** Equation (1) has a rational solution if and only if
both of the following equations are solvable in integers.

$$
4p=u^2+3v^2,\qquad 4d=a^2+7b^2. \tag{2}
$$

When (2) holds, we can construct an integral table $Q$ with

$$
Q\mathbf1=Q^T\mathbf1=k\mathbf1,\qquad
Q^TQ=QQ^T=dI_7+\lambda mJ_7. \tag{3}
$$

We can also construct a self-dual subgroup $C$ of $L/pL$ on which
$x^Tx/2$ vanishes modulo $p$, taking the half on integral lifts.
For **any** such $Q,C$ and **any finite set of primes**, there is
one rational solution of (1) with

$$
AH=HQ,\qquad A^TH=HQ^T,\qquad
\operatorname{im}(A|_L\bmod p)=C \tag{4}
$$

whose denominators avoid all those primes and all prime factors of
$p$. At 511 we exhibit a choice of $C$ for which no integral solution
exists, even though these rational solutions exist for every finite set.

The theorem concerns integrality of the Gram factor. It does not impose
the separate equations $A_{ij}^2=A_{ij}$ on the local solutions.

| $n$ | $p$ | $d$ | $(u,v)$ | $(a,b)$ |
|---:|---:|---:|---|---|
| 511 | 127 | 200 | $(20,6)$ | $(10,10)$ |
| 1687 | 421 | 662 | $(22,20)$ | $(25,17)$ |
| 5299 | 1324 | 2081 | $(64,20)$ | $(34,32)$ |
| 7399 | 1849 | 2906 | $(86,0)$ | $(107,5)$ |

For comparison, at 931 and 1099 the first equation fails at 29 and
137 respectively. The table lists arithmetic examples, without any
assertion of equality at these orders.

## 1. Extracting the two norms

A rational solution preserves the group constants and $L_\mathbb Q$
because it commutes with the common Gram matrix. Its induced matrix
$Q$ on group constants satisfies (3) over the rationals. On the
zero-sum space of dimension six in the group coordinates, $Q$ scales
the form by $d$. On $L_\mathbb Q$, $A$ scales it by $p$.

We use an elementary fact. Suppose an integral form $B$ of rank $2h$
has determinant prime to an odd prime $\ell$. If a rational
similitude has multiplier $c$ with odd $\ell$-adic valuation, then
$(-1)^h\det B$ is a square modulo $\ell$. Indeed, over the local
integers one can choose source and target bases with
$T e_i=\ell^{s_i} f_i$, by the elementary divisor theorem, allowing
negative exponents. The adjoint has the same exponents, since $B$
is unimodular there. It equals $cT^{-1}$, so the sorted exponents
satisfy $s_i+s_{2h+1-i}=\operatorname{ord}_\ell c$. Consequently
the first $h$ vectors $f_i$ are mutually orthogonal modulo $\ell$,
including self-pairings. In a basis beginning with these vectors
the Gram determinant is $(-1)^h$ times a square.

The rank-six form has determinant seven. Thus every odd prime
$\ell\ne7$ at which $-7$ is a nonsquare occurs to even exponent
in $d$. This excludes $3\mid m$. Indeed $r^2=4m-3$ would give
$m\equiv3\bmod9$ and $\operatorname{ord}_3 d=1$.
Hence $m\equiv1\bmod3$, $\gcd(m,p)=1$ and $p\equiv1\bmod3$.

The second form has rank $7(m-1)$ divisible by four and determinant
$m^7$. If an odd prime $\ell$ divides $p$ to odd exponent, $m$ is
a square modulo $\ell$. Now

$$
4p=r^2+3m
$$

shows that $-3$ is a square there. Such a prime is $1\bmod3$,
by the discriminant of $t^2+t+1$. The exponent of two in $p$
is even as well, since $p\equiv1\bmod3$.

These prime conditions give (2). For completeness both rings
$\mathbb Z[(1+\sqrt{-j})/2]$, $j=3,7$, are norm Euclidean.
Rounding first in the imaginary direction and then horizontally
gives squared error at most $j/16+1/4<1$. At an odd prime where
$-j$ is a square, including zero, the minimum polynomial of the
generator has a root. The kernel of evaluation there is an ideal
of index $\ell$, so a generator has norm $\ell$. For $j=7$ the
generator of the ring itself has norm two. All other required
prime powers have even exponent and come from rational integers.
Multiplying gives (2). Conversely a prime at which the polynomial
is irreducible can divide a norm only to even exponent, by reduction
to the residue field and division by that prime. In particular
(2) also implies $3\nmid m$ and $\gcd(m,p)=1$.

## 2. Building the table and the rational map

Let $S$ be the skew matrix on $\mathbb F_7$ with
$S_{ij}$ the quadratic character of $j-i$, zero on the diagonal.
Then $S\mathbf1=0$ and $SS^T=7I-J$, by the three nonzero squares
$1,2,4$. Since $k^2=d+7m\lambda$, choose the sign of $a$ so that
$a\equiv 2k\bmod7$. Use

$$
Q=\frac{aI+bS+tJ}{2},\qquad t=(2k-a)/7.
$$

The integers $a,b,t$ have the same parity. On the zero-sum space
the skew terms in the Gram cancel, leaving $(a^2+7b^2)I/4=dI$.
The constant line gives (3). In fact every table satisfying (3)
has entries strictly between zero and $m$, since each column of
$mJ-2Q$ has squared length $10m-3<m^2$.

For a rational map on $L$ it suffices to scale the form on one
$A_{m-1}$ by $p$. If $p$ is a square, use scalar multiplication.
Otherwise put $x=u/2$, $y=v/2$ and write

$$
X+Y\sqrt p=\frac{y(r+2\sqrt p)}{x+\sqrt p}.
$$

Taking norms gives $X^2-pY^2=m$ since $x^2-p=-3y^2$.
Thus the form $\langle p,m\rangle$ represents one, on
$(Y/X,1/X)$, and is isometric to $\langle1,pm\rangle$
by orthogonalization. Also $pI_4$ is isometric to $I_4$
by quaternion multiplication with coordinates $(x,y,y,y)$.
Writing $B$ for the form on $A_{m-1}$ gives

$$
\begin{aligned}
pB\perp\langle pm,1\rangle
 &\simeq pI_m\perp\langle1\rangle\\
 &\simeq I_{m-1}\perp\langle p,1\rangle
 \simeq I_m\perp\langle p\rangle\\
 &\simeq B\perp\langle m,p\rangle
 \simeq B\perp\langle1,pm\rangle .
\end{aligned}
$$

Here $I_m\simeq B\perp\langle m\rangle$ by splitting off the
constant line, and the second isometry uses $4\mid m-1$.
Cancelling the two common lines gives
$pB\simeq B$. Cancellation is constructive. A reflection in the
difference of two distinct vectors of equal positive length sends
one to the other, and then one restricts to their perpendiculars.

Use the resulting map on each group and use $Q$ on group constants.
The two orthogonal summands give (1) and the first two equations
in (4).

## 3. Choosing the subgroup

The dot pairing on $L/pL$ is perfect since $\gcd(m,p)=1$.
The lattice $L$ is even, so $x^Tx/2\bmod p$ is well defined.
Work at each exact prime power $\ell^e$ in $p$.

For $e=2s$ take the multiples of $\ell^s$. For $e=2s+1$ take
$\ell^s$ times the inverse image of a half-dimensional totally
isotropic space modulo $\ell$. In the odd-exponent case $\ell$ is
odd, $-3$ is a square modulo $\ell$ by (2), and $m$ is a square by
$4p=r^2+3m$. The required space therefore exists by the hyperbolic
splitting argument in the [completion proof](completion.md).
In either case the quadratic form vanishes and the order is the
square root of the ambient order. Combining by the Chinese remainder
theorem gives a self-dual $C$.

## 4. Integrality at any prescribed primes

Fix any $Q,C$ as in the theorem. We first build a solution over the
$\ell$-adic integers at each requested prime, including those in $p$.

**Away from $m$.** The two summands of the coordinate space split
integrally, since the group average has denominator $m$. On $L$
take the inverse image $L_C$ of $C$ and divide its dot form by $p$.
This is even and integral. Its determinant is $m^7$, since the
index $p^{7(m-1)/2}$ cancels the scaling. Thus $L$ and the scaled
$L_C$ are unimodular at $\ell$ and have the same determinant.
They are isometric there.

Here are details of the last local assertion. At odd $\ell$,
diagonalize modulo $\ell$ and pair off nonsquare entries. Any
nonzero field element is a sum of two squares by the sizes of the
two sets of squares involved, so a pair of identical nonsquares
can be replaced by two ones. This proves isometry modulo $\ell$.
For Gram matrices $B,D$, a basis with error $D-B$ divisible by
$\ell^j$ can be corrected by $I+B^{-1}(D-B)/2$ to attain precision
$\ell^{2j}$.

At two, an even unimodular form splits into planes with odd off-diagonal
entry. In rank at least four the half-norm has a nonzero zero modulo
two. Indeed use one plane if possible, and otherwise add vectors
of odd half-norm from two orthogonal planes. Lift the zero by
successive powers of two using a vector pairing oddly with it.
Pair the resulting primitive isotropic vector with a vector of
pairing one, then subtract the latter's half-norm times the first
vector to split a hyperbolic plane. In the last plane
$\left(\begin{smallmatrix}2a&b\\b&2c\end{smallmatrix}\right)$
the determinant modulo eight distinguishes the split case $7$
from the other case $3$. In the latter, $a,c$ are odd. Take a
vector of half-norm one by lifting modulo two and pair it with
a vector of pairing one. In this basis replace the second vector
$f$ by $f+t(e-2f)$. Its pairing stays one and its half-norm
$c+(1-4c)t+(4c-1)t^2$ can be made one by lifting from $t=0\bmod2$.
Thus the two forms have the same final plane.

An isometry from $L$ onto the scaled $L_C$ is the required local
similitude. Use $Q$ on group constants as before.

**At $\ell\mid m$.** Here $\ell$ is odd and $p$ is a unit.
Inside each group separate the zero-sum space on the first $m-1$
positions, the all-ones vector $h_j$ and
$v_j=h_j-m e_{j,m}$. These spaces are orthogonal. On the first
spaces use the scalar $\sqrt p$, which lifts from $r/2$ modulo
$\ell$. On the $h_j$ use $Q$, and on the $v_j$ use a matrix $R$
with

$$
R^TR=pI,\qquad R\equiv Q\pmod m
$$

over the local integers. Such a matrix exists since $Q^TQ\equiv pI$
modulo $m$. The odd-prime correction just given starts at $Q$ and
preserves that congruence. This defines an integral map on the full
coordinate lattice. In fact the images of
$e_{j,m}=(h_j-v_j)/m$ are integral by the congruence, and $m-1$
is invertible. This proves the local claim.

**One rational map.** Fix the rational similitude on $L$ from
Section 2. The local similitudes differ from it on the right by
orthogonal maps. Arrange determinant $+1$ for these maps by
precomposing locally with a transposition within a source group
when needed. This does not change the image subgroup.

Each orthogonal map is a product of reflections in vectors of
nonzero squared length. To see this, on a nonisotropic vector $e$
compare $e$ and its image. At least one of their sum and difference
has nonzero squared length. Reflection in that vector takes the
image to $e$ or $-e$, and a reflection in $e$ corrects the sign.
Continue on the perpendicular space. Thus we have even lists of
reflections, which we can pad with equal pairs to the same length.

Approximate the reflecting vectors in a rational basis of $L$
simultaneously at the chosen primes. Clearing denominators and
applying the Chinese remainder theorem to the coordinates does
this to arbitrary precision. Reflections are rational functions
continuous wherever their denominators are nonzero. The resulting
single rational similitude therefore gives an integral local matrix
at each chosen prime and the prescribed image modulo $p$ if the
precision is high enough. Keeping the table fixed throughout proves
(4) and the theorem.

## 5. A genuine gap at 511

In one group take the vector

$$
w=(11,-11,2,-2,1,-1,1,-1,0,\ldots,0)
$$

and put zeros in the other groups. It has squared length 254.
Extend its residue to a maximal totally isotropic $C$ modulo 127.
For any table (3) the theorem supplies all the simultaneous
integrality statements above.

But for an integral solution with this image we would have
$127L\subseteq AL$ by (1), hence $w\in AL$. Its preimage has
squared length two in $L$, so it is the difference of two coordinate
vectors in the same group. Then $w$ is a difference of binary
columns, impossible at the first coordinate. This explains the need
for a global test such as the [root criterion](roots.md).
