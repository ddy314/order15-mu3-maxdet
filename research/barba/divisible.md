# A Hadamard border with a group-divisible interior

There is a way to choose just $2q+3$ blocks so that, in every
completion, the remaining square is a symmetric group-divisible
design. It suffices to construct **one** of its two Gram matrices.
The second partition and all the required group counts follow by
integrality. No permutations of the groups are assumed.

The [construction for even prime powers](even.md) realizes this
interior for every $q=2^e\ge4$, including the case of order 145.

Write $q=2t$, $t\ge2$, and put

$$
n=2t-1,\quad m=4t+2,\quad h=m+1,\quad v=mn+h,
\quad c=t-1,
$$

$$
k=4t^2,\quad \lambda=t(2t-1),\quad d=t(2t+1),\quad
k'=1+mc,\quad \lambda_2=2tc,\quad \lambda_1=\lambda_2-(t+1).
$$

Let $H$ be the $mn\times m$ indicator matrix of $m$ groups of
size $n$. As usual $J$ denotes an all-ones matrix of the indicated
size.

**Theorem.** Given a Hadamard matrix of order $h+1$, the $h$
blocks in (2) below have a completion to a symmetric
$(v,k,\lambda)$ design if and only if there is a square binary
matrix $R$ of order $mn$ with

$$
RR^T=dI-(t+1)HH^T+\lambda_2J. \tag{1}
$$

In other words its rows have weight $k'$, two in the same group
meet in $\lambda_1$, and two in different groups meet in
$\lambda_2$. Up to assigning the column groups, (1) alone
recovers the full incidence matrix. We make no claim that every
Barba design contains this border.

| $v$ | $h$ | $m$ | $n$ | order of $R$ | $k'$ | $\lambda_1$ | $\lambda_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 41 | 11 | 10 | 3 | 30 | 11 | 1 | 4 |
| 85 | 15 | 14 | 5 | 70 | 29 | 8 | 12 |
| 145 | 19 | 18 | 7 | 126 | 55 | 19 | 24 |

The three required Hadamard matrices are elementary. At 16 take
the character table of $\mathbb F_2^4$. At 12 and 20 border the
square of order $p=11,19$ with ones along a new first row and
column. In its core put $+1$ at differences that are nonzero
squares modulo $p$, and $-1$ elsewhere. The core is $C-I$ with
$C_{ij}=\chi(i-j)$ for the quadratic character extended by zero.
Here $C^T=-C$ and $CC^T=pI-J$. For distinct $i,j$ the ratio
$(i-x)/(j-x)$ runs through all field elements other than 1 as
$x$ runs through the field other than $j$, giving the off-diagonal
entry $-1$. This verifies the Hadamard condition.

## 1. The border determines every possible further row

Normalize the Hadamard matrix to have first row and column all
positive. In the core take the incidence matrix of the positive
entries. Its line sums are $2t+1$ and its row and column Grams
are $(t+1)I+tJ$. Single out a row $x$, putting its $2t+2$ zeros
first and its $2t+1$ ones last. Delete that row to get $V$.
Complement just the first $2t+2$ columns of $V$ to get $W$.
Each row of $V$ has $t+1$ ones in the first part and $t$ in
the second. Thus

$$
VV^T=WW^T=(t+1)I+tJ.
$$

Put $U=\operatorname{diag}(I_{2t+2},J_{2t+1}-I_{2t+1})$ and take
the initial rows

$$
[\,U\mid V^TH^T\,]. \tag{2}
$$

Their Gram is $UU^T+n((t+1)I+tJ-x^Tx)=dI+\lambda J$.
Take a new binary row $[s\mid z]$ and denote its weights in
the two parts of $s$ and in $z$ by $u,\ell,w$. Its size and
the sums of its intersections with the two parts of (2) give

$$
u+\ell+w=k,\qquad
u+(t+1)w=(2t+2)\lambda,\qquad
2t\ell+tw=(2t+1)\lambda .
$$

Thus $u=t+1,\ell=t,w=k'$. Write $y=zH-c\mathbf1^T$. It is
integral and sums to one. Using the column sums of $V$, the
individual intersection equations become

$$
sU^T+zHV=\lambda\mathbf1^T
\quad\Longleftrightarrow\quad
yV=(\mathbf1^T-s_{\rm first},s_{\rm last}).
$$

Taking squared norms gives $(t+1)\|y\|^2+t=2t+1$.
Consequently $y$ is one of the unit rows $e_i$. This proves the
following exact description, with a converse by substitution.

* A further row has a type $i\in\{1,\ldots,m\}$ and $s=W_i$.
* It has $t$ ones in column group $i$ of $z$ and $c$ ones in
  every other group, or $zH=e_i+c\mathbf1^T$.
* The required intersections of the $z$ rows are $\lambda_1$
  within a type and $\lambda_2$ between types, by $WW^T$.

In a full design all column sums are $k$. If the type
multiplicities form a column $a$, then
$W^Ta=k\mathbf1-U^T\mathbf1$. The solution is unique by
$WW^T$, and $a=n\mathbf1$ works by the column sums of $W$.
This proves necessity of (1).

## 2. The second partition is forced

Suppose only (1). Its diagonal gives $R\mathbf1=k'\mathbf1$
by binarity. On group-constant vectors perpendicular to the
ones, the Gram eigenvalue is $d-(t+1)n=1$. On group contrasts
it is $d$ and on constants it is $1+mn\lambda_2=(k')^2$.
Thus $R$ is invertible and $R^T\mathbf1=k'\mathbf1$.

Form the integral matrix $Z=R^TH-cJ$. Then

$$
Z\mathbf1=\mathbf1,\qquad
Z^TZ=nI,\qquad RZ=H+cJ,
$$

by (1) and $n\lambda_2=2c+mc^2$. Each of the $mn$ rows of $Z$
has squared norm at least one and their total is $mn$.
Every row is therefore a unit row with positive sign, and each
unit row occurs $n$ times. Order the columns of $R$ to make
$Z=H$. Now the two identities $RH=R^TH=H+cJ$ hold. In
particular $HH^T$ commutes with $R$ and $R^TR$ has the same
form as (1).

The promised construction is

$$
\begin{pmatrix}
U & V^TH^T\\
HW & R
\end{pmatrix}. \tag{3}
$$

Section 1 checks all of its row products. Even with only a partial
$R$ one can use (3) as soon as the individual group counts and
pair intersections hold. At 85 or 145 one whole type may then
be left out, since its size is at most seven and the
[completion theorem](completion.md) applies.

## 3. At 85 only 28 rows need to be selected jointly

For a row $z$ of type $i$ project off its group averages,

$$
z^\circ=z-(e_i+c\mathbf1^T)H^T/n.
$$

The vector belongs to the space of contrasts, meaning zero sum
on each group. Over either $\mathbb F_3$ or $\mathbb F_7$ this
space is nondegenerate of dimension 56 because $n=5$ is a unit.
For a compatible set the Gram of the projected rows is the
corresponding principal submatrix of

$$
d(I-HH^T/n). \tag{4}
$$

This follows from the group counts and $n\lambda_2=2c+mc^2$.
The full matrix (1) exists if and only if the following choices
can be made.

1. Select 28 compatible rows of the prescribed types and group
   counts, with their projections independent over both fields.
2. Find 35 distinct further rows with the required individual
   group counts and intersections with the first 28.

Indeed the first 28 projections span a self-dual space over
either field. Thus (4) modulo 21 holds automatically between
any two new rows. For equal types the intersections are then
8 or 29, with 29 meaning equality. For distinct types only
12 is possible. The 63 rows give 78 blocks together with (2).
They complete, and every further row in a completion must
occur among the individual solutions. As in the
[common basis theorem](half.md), there are either at most 34
or exactly 42 such solutions.

For necessity we must find a common basis among the actual rows
of a full $R$. In any subset let $x_i$ be the number in type $i$.
Over $\mathbb F_p$ the part of $I-HH^T/5$ on this subset has
rank $\sum_i f_p(x_i)$, where

$$
f_p(x)=x-[\,x>0\text{ and }x\equiv5\pmod p\,].
$$

As in [Section 3 of the selection proof](half.md), lift any
two relations among the projected rows and divide their Gram
product by $d=21$. The relation space is totally isotropic for
this restricted form modulo $p$. Thus the rank of the projected
rows is at least $\frac12\sum_i f_p(x_i)$.

For complementary subsets $f_3(x)+f_7(5-x)\ge4$ for
$0\le x\le5$. The first term loses one at 2 and 5 and the
second at 0. Summing and dividing by two gives 28. The
[two-list argument](half.md) now selects the required rows.

A [cyclotomic construction](cyclotomic.md) absorbs the group
counts into one congruence. It yields a full example at 41.
