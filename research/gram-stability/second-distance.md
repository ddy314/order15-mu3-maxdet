# A gap above the minimum trade and an exact inverse theorem

Let $X,Y$ be distinct $n\times n$ matrices over $\mu_3$ with
$XX^*=YY^*=nI$. Write $t$ for the number of entries in which they
differ. We compare the actual entries, allowing all trades, including
those coming from equivalences.

**Theorem.** If $t<4n/3$, then the changes are on complete
rectangles $I_s\times J_s$, disjoint in both rows and columns.
All rectangles have the same area $a$. Each changed block of $X$
has rank one, and $Y$ multiplies every such block by the same
$\rho\in\mu_3\setminus\{1\}$.

If there are $m$ rectangles then $t=ma\ge n$ and
$$
 4n/a-3=(m/j)^2
 \quad\text{for some integer }1\le j\le m,\quad j\equiv m\pmod2. \tag{1}
$$
At $t=n$ only $m=1,3$ occur. Above $n$ we have the gap
$$
 t>n\quad\Longrightarrow\quad t>n+\sqrt n/2 .
$$
This last statement also holds without $t<4n/3$.

**For orders with no prime divisor congruent to one modulo three**
the gap is much larger. At these orders
$$
 t=n\qquad\text{or}\qquad t\ge4n/3 .
$$
In particular the next distance after $n$ is **exactly** $4n/3$
at each order $n=3^r$ with $r\ge1$. Both distances can be realized
starting from the same Fourier matrix.

The [near-equality theorem](trades.md) allows errors in both Gram
matrices and an alternative of small operator norm. Here a pointwise
identity for exact matrices detects a missing corner with the same
strength as a whole row of errors. This gives the rectangles directly.
Section 3 gives a converse that constructs a trade from block sums.
The [linear error theorem](repair.md) shows that the rectangle
description survives Gram errors, with a sharp order of accuracy.
The [converse construction](exact-lift.md) shows that the positive
values of $t/n$ are dense in $[1,\infty)$ over all orders. The
[exact spectrum theorem](spectrum.md) answers the converse above
the threshold and gives the remaining rational conditions below it.

## 1. A missing corner is impossible

Let $A$ be the set of changed positions, $D=Y-X$. From exact
orthogonality we have
$$
 YD^*X=-nD .
$$
For each $e=(i,j)\in A$ this says that the sum over $f=(k,l)\in A$
of the sixth roots
$$
 -Y_{il}\overline{D_{kl}}X_{kj}/D_{ij}
$$
is $n$. Thus $t\ge n$. If $Y_e/X_e$ and $Y_f/X_f$ are different,
the summand belongs to $-\mu_3$, with real part at most $1/2$.
If both multipliers occur, take $e$ in the smaller class. At least
$t/2$ terms cost at least $1/2$ apiece in real part, contradicting
$t-n<t/4$.

With the common multiplier $\rho$, define an array on **all**
positions by
$$
 Z_{ij}=\sum_{(k,l)\in A}Y_{il}X_{kj}/X_{kl}
 =\begin{cases}
 n\rho X_{ij} &(i,j)\in A,\\
 0 & (i,j)\notin A .
 \end{cases} \tag{2}
$$
This is the same matrix identity since
$-(\rho-1)/(\bar\rho-1)=\rho$. At any changed position all but
$2(t-n)/3$ summands agree with $\rho X_{ij}$, by taking real
parts after division by this phase.

Suppose rows $i,i'$ are both changed in column $j$. Except for
at most $4(t-n)/3$ choices of $(k,l)\in A$, we have
$$
 Y_{il}/X_{ij}=Y_{i'l}/X_{i'j}.
$$
In (2) for an arbitrary column $b$ it follows that
$$
 \left|Z_{ib}/X_{ij}-Z_{i'b}/X_{i'j}\right|
 \le 4\sqrt3(t-n)/3<n .
$$
But the two values belong to $\{0\}\cup n\mu_3$, so they coincide.
The rows have identical change sets and are proportional there.
This proves the disjoint rectangle description including rank one.

In fact when the multiplier is known to be common, the argument
works up to $t<3n/2$. If the two values disagree, take real parts
in the direction of a nonzero one. The absolute projected difference
is at least $n$, but each differing summand contributes at most $3/2$.
This would give $n\le2(t-n)$. The equal-area proof below only
requires $t<2n$.

## 2. Orthogonality makes all areas equal

By third-root row and column scalings make $X$ identically one
on the rectangles. Let $h_s=|I_s|$, $w_s=|J_s|$, and use normalized
indicator vectors $u_s,v_s$ of $I_s,J_s$ respectively. Then
$$
 D=(\rho-1)\sum_s\sqrt{h_sw_s}\,u_s v_s^*,\qquad
 DD^*X=XD^*D .
$$
The second equation follows by expanding both products. For each
area $a$, the two eigenspaces for $3a$ are the spans of the
corresponding $u_s$ and $v_s$, and $X/\sqrt n$ maps the latter
unitarily onto the former.

Within one area choose $s$ of smallest height. We get
$$
 n=\sum_{r:\ h_rw_r=a}|u_s^*Xv_r|^2
 \le \sum_{r:\ h_rw_r=a} h_s w_r
 \le \sum_{r:\ h_rw_r=a}h_rw_r .
$$
Two distinct areas would cost at least $2n$ changes. Thus every
rectangle has area $a$.

## 3. Compression and the inverse construction

Put $U=(u_s)_s$, $V=(v_s)_s$ and $B=U^*XV/\sqrt a$. Then
$$
 BV^*=\frac1{\sqrt a}U^*X,\qquad
 UB=\frac1{\sqrt a}XV,\qquad BB^*=(n/a)I .
$$
The diagonal entries of $B$ are one. Each block $X[I_s,J_r]$
has constant row sums and constant column sums by these identities.
The sums over $J_r$ vanish outside all the row sets, with the
transposed condition as well. Writing $B=I+\bar\rho C$, the
corresponding compression of $Y$ is $B'=B+(\rho-1)I$. Equality
of their Grams is equivalent to $C=C^*$, by expanding the cross
terms. Consequently
$$
 C_{ss}=0,\qquad C^2-C=(n/a-1)I . \tag{3}
$$

**Converse.** Start with a ternary Hadamard $X$, rectangles disjoint
in both rows and columns, of area $a$ on which it is one, and a third root $\rho\ne1$. It
suffices to have $XV=\sqrt a\,UB$ for a matrix $B$ with
$\rho(B-I)$ Hermitian. This condition tests only row sums on the
column sets. In fact $X/\sqrt n$ is unitary, so the other compression
identities follow. Replacing $B$ by $B'$ preserves its Gram and
leaves the action on the orthogonal complement unchanged. In the
original coordinates this replaces exactly the prescribed rectangles
by $\rho$. No bound on the total area is needed for sufficiency.

At $t=n$ equality holds throughout Section 2, so all heights are
equal, all widths are equal and the cross blocks are constant.
The phase rule in (3) then gives the [minimum trades](trades.md).

## 4. The trace and the two gaps

The eigenvalues in (3) are $(1\pm d)/2$ with $d=\sqrt{4n/a-3}$.
Here $a\le n$ by testing a single rectangle. Since the trace is
zero the multiplicity of the lower root exceeds that of the upper
by $j=m/d$, proving (1). At $t=n$, $d^2=4m-3$, so $d$ is an
integer dividing $m$ and hence dividing three. This gives $m=1,3$.

Suppose $n<t<4n/3$. Necessarily $m\ge4$, by (1) for $m=1,2,3$.
Write $m/j=b/c$ in lowest terms. Then $a=A c^2$ with $A$ an
integer, and $4n=A(b^2+3c^2)$, by (1).

**The prime divisor test.** If $n$ has no prime divisor congruent
to one modulo three, $b^2+3c^2\le12$. Indeed no odd prime
congruent to two modulo three can divide it, since $-3$ has no
square root there, by the quadratic for a nontrivial cube root.
Coprimality permits at most one factor of three, and the only
even case has $b,c$ odd with $b^2+3c^2\equiv4\bmod8$.
Thus $d\le3$, giving $n/a\le3$. This contradicts $m\ge4$
and $ma<4n/3$.

**A uniform gap in the compression.** Put $\lambda=n/a$ and
$\kappa=m-\lambda>0$. We claim that $\kappa\ge1/4$. In fact all
off-diagonal entries of $C$ lie in the convex hull of $\mu_3$.
For $h_s\le h_r$, $C_{sr}$ is $\sqrt{h_s/h_r}$ times an average
of third roots, using $h_rw_r=a$. The reverse entry is its conjugate.
By (3) we have
$$
 \sum_{r\ne s}(1-|C_{sr}|^2)=\kappa .
$$
Suppose $\kappa<1/4$. For an off-diagonal entry $z$ let $\alpha$
be the largest of its three barycentric coordinates. Then
$\alpha\ge(1+2|z|^2)/3>5/6$ since the right side is the sum of the
three squared coordinates. Its distance to the corresponding root
is at most $\sqrt3(1-\alpha)\le1-|z|^2$, the last inequality
following from $1-|z|^2\ge3\alpha(1-\alpha)$.

Round to these vertices to obtain a Hermitian $C_0$ with zero
diagonal. Every absolute row or column sum of $C-C_0$ is less
than $1/4$. Since entries of both matrices have modulus at most
one, $C_0^2-C_0$ differs from $C^2-C$ by less than $3/4$
entrywise. Its off-diagonal entries are Eisenstein integers,
hence zero. Thus $C_0^2-C_0=(m-1)I$, and the same trace argument
as for $t=n$ gives $m=1,3$, impossible.

**Returning to the original distance.** There must be an unchanged
row or an unchanged column. Otherwise
$$
 2n=\sum_s(h_s+w_s)\le m(a+1)
$$
would force $a=1$ by $ma<4n/3$, and then $t\le n$. Transpose
if needed to have an unchanged row. Each $w_s$ is a multiple of
three by the zero-sum condition of Section 3. Hence $3\mid a$,
and $a=3$ would force every height to equal one. An unchanged
column would then be impossible and $t=n$, so $a\ge6$.
We have $3\mid A$, by $3\mid a$ if $3\nmid c$ and by $3\mid n$
if $3\mid c$. The divisibility of $n$ follows by orthogonality.

Put $u=4j^2-m$ and $g=\gcd(j,u)$, so $c=j/g$. The inequalities
$\lambda<m<4\lambda/3$ imply
$$
 1\le u\le j^2+1,\qquad j\ge2 .
$$
Indeed $m<4j^2$ and $3j^2<m^2/(m-1)=m+1+1/(m-1)$.
Now
$$
 \kappa=u-\frac{u^2}{4j^2}-\frac34 .
$$
In particular $u=1$ is excluded by $\kappa\ge1/4$.
On $[2,j^2+1]$ the function
$\kappa/u=1-u/(4j^2)-3/(4u)$ is concave, and at both endpoints
it is at least $1/2$. As $n<4aj^2$,
$$
 \frac{t-n}{\sqrt n}>\frac{\sqrt A\,\kappa}{2g}.
$$
If $g<u$ we have $g\le u/2$ and this proves the gap.
If $g=u$ it suffices that $A\ge4$. In the remaining case
$A=3$, $g=u$ we have $c\ge2$ since $a\ge6$. Thus
$$
 \kappa/u=1-\frac{1}{4uc^2}-\frac{3}{4u}\ge\frac{19}{32}>\frac1{\sqrt3}.
$$
This proves $t-n>\sqrt n/2$ throughout the interval. For
$t\ge4n/3$ it is immediate as $n\ge3$ whenever $t>n$.

## 5. Attaining the second distance

In the order-three Fourier matrix multiply the first row by
$\omega$ and the first column by $\bar\omega$. The intersection
stays fixed, and four entries change. For $n=3^r$, write the
Fourier matrix as $F_3\otimes F_{3^{r-1}}$ with the second factor
indexed by the vector space over $\mathbb F_3$. At one fixed row
index of the second factor use the altered $F_3$ on the three
corresponding rows. These three rows are still orthogonal, and
orthogonality to every other row follows from the second factor.
The distance is $4\cdot3^{r-1}$. An ordinary row scaling has
distance $n$.

The same two constructions work at order $3v$ whenever a ternary
Hadamard matrix of order $v$ is available. At orders having a
prime factor congruent to one modulo three, (1) alone does not
settle which intermediate distances can be attained. The
[lifting argument](exact-lift.md) realizes one infinite family
of solutions of (3) as block sums of ternary Hadamard matrices.
