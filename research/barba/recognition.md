# Recovering the plane from an unlabelled design

We study the [even prime power construction](even.md) for
$q=2^e\ge8$. Use for each $D_i$ the incidence matrix of the
nonzero vectors and the hyperplanes of $\mathbb F_2^e$, in any
orderings. The orders may be chosen independently in the $q+1$
directions. We also allow any assignment of the $2(q+1)$ rows
of the border matrix $W$ to the interior groups, permuting $V$
in the same way.

**Theorem.** The incidence matrix determines the two halves of
the interior, the pairs of interior columns, the directed incidence
matrix $C$ on the pairs, and all the hyperplane systems $D_i$.
The only possible changes of coordinates on the pairs are

$$
x\longmapsto a x^{2^j},\qquad
a\in\mathbb F_{q^2}^{\,*},\quad 0\le j<2e.
\tag{1}
$$

Four distinct rows can sum to zero over $\mathbb F_2$.
Four distinct columns never do. In particular transposition
does not identify any two designs from this construction.

This allows an [exact count at order 145](count.md). In general,
even fixing the border and its assignment, the number of inequivalent
optimal matrices is at least

$$
\frac{1}{2e(q^2-1)}
\left(\frac{(q-1)!}{|\operatorname{GL}(e,2)|}\right)^{q+1}.
\tag{*}
$$

Indeed a permutation of the nonzero vectors preserving the
hyperplanes preserves their intersections. In particular it
preserves the two-dimensional subspaces and hence the third
vector $x+y$ on each line through distinct $x,y$ in projective
space. Extending by zero makes the permutation linear. Thus
the expression in parentheses counts the systems on one fixed
direction, and (1) bounds the number of choices in an isomorphism
class. Both sign Grams are $(v-1)I+J$, so in an equivalence
between normalized matrices all row signs agree and all column
signs agree. The positive line sums make the signs cancel.
Transposition is excluded by the theorem.

The logarithm of (*) is asymptotic to $q^2\log q$, or
$\tfrac14 v\log v$, since $|\operatorname{GL}(e,2)|\le 2^{e^2}$.
The proof below uses the original incidence matrix, with no
marked points or blocks.

## 1. Recognizing the upper groups

Call a set of four distinct vectors with binary sum zero a
quadruple. Keep the notation of the construction, in particular
$K$ has ones within the $q+1$ groups of size $q-1$, and $L=C^T$.
The interior is

$$
\begin{pmatrix}
 K+D(C-I)&D(C+I)\\
 J-(L^2+L)/2&(L^2-L)/2
\end{pmatrix}.
\tag{2}
$$

Call the first $2q+3$ rows and columns the border. The other rows
come in upper and lower groups according to (2).

A quadruple of rows cannot mix border and interior. The same
holds for columns. Indeed, restricted to the border on the other
side, border vectors are rows of
$U=\operatorname{diag}(I_{q+2},J_{q+1}-I_{q+1})$, while interior
vectors are rows of $W$ or $V$. These last vectors have weight
$q+1$ and distances zero or $q+2$. Two distinct rows of $U$ have
distance 2 or $q+1$. Three distinct rows of $U$ cannot sum to a
vector of weight $q+1$. By parity one or three of them would
have to be in the first part, giving weight three in either case.
If three interior restrictions sum to a row of $U$, that row
must be a unit vector by parity. The three restrictions would
have to be distinct. Each would have distance $q+2$ from the
unit vector, so all would be zero at its position, a contradiction.
Four border vectors alone are impossible since the only nonzero
binary relation on the rows of $U$ has length $q+1$.

Now add the two halves of each interior row of (2) modulo two.
An upper row gives the indicator of its direction. A lower row
gives the complement of a row of $L$. The latter row of $L$
indicates a line of $q$ points, with at most one in each direction.
If a quadruple uses any lower rows, the sum of their line
indicators must be constant on each direction. Since $q-1>4$,
this sum must vanish. But each of the lines has at most three
points covered by the other lines. Hence only upper rows occur,
and each direction occurs evenly.

Two rows in each of two distinct upper groups are also impossible.
In group $i$ the sum of two different rows of $D_i$ is a nonzero
linear functional, with support of size $q/2$. In the right half
of (2), outside direction $i$, the resulting sum is the disjoint
union of the corresponding $q/2$ rows of $C$. If the same sum
came from group $j$, the two unions would agree outside $i,j$.
This gives $(q-1)q/2$ common positions. But a row of $C$ in
one direction meets a row in a different direction just once,
giving at most $(q/2)^2$.

Within an upper group a quadruple occurs precisely when the four
nonzero linear functionals sum to zero. Necessity follows on the
diagonal block of the right half, and sufficiency follows from
(2), since the four restrictions on the border agree. Any two
distinct nonzero functionals belong to such a quadruple. For
example choose a third outside their span and take the sum of
the three as the fourth.

Thus the graph joining rows that occur together in a quadruple
has exactly $q+1$ nontrivial components. They are the upper groups.

## 2. Recovering the column pairs and the directed incidence

The border columns are exactly the columns constant within every
upper group. In an interior column, each upper group has weight
$c=q/2-1$ or $c+1$. Complement its restriction on a group of
weight $c+1$ to put all weights at $c$.

The resulting columns on the upper rows are precisely two copies
of $D(C+I)$. These have no repetitions within one copy. Indeed
each block of $C+I$ is a permutation matrix and $D_i$ has distinct
columns. Two equal columns of $D(C+I)$ would therefore give equal
columns of $C+I$. Columns with the same direction differ on their
own group, and columns from different directions would coincide
in $q-1$ positions of $C$ outside their own groups, whereas they
meet just once.

This recovers each pair. Its first member required one
complementation, on its own direction, and its second required
none. Restricting the second members of direction $i$ to the
upper rows of $i$ gives $D_i$. Comparing the other restrictions
with these columns of $D_i$ now recovers each permutation block
of $C+I$, including its row labels on the same set of pairs.

Of the remaining rows, the border rows have weight 1 or $q$ on
the border columns. The lower rows have weight $q+1$ there.
The sum of the two halves in (2) identifies each lower row by
the corresponding row of $L$, since these rows are distinct.

## 3. Exactly which coordinate changes preserve the incidence?

Identify the plane with the quadratic extension by sending
$(u,v)$ to $u+v\theta$ where $\theta^2+\theta+\delta=0$ as in
[the construction](even.md). Then $Q$ is the norm and

$$
C_{xy}=[\,\operatorname{Tr}_{q^2/q}(x/y)=1\,].
\tag{3}
$$

All maps (1) preserve this relation. Conversely a permutation
preserving it carries the affine lines avoiding zero to such
lines. The directions, recovered also as parallel classes of
the columns, give the lines through zero after zero is adjoined
and fixed. The permutation $f$ is therefore an affine plane
collineation fixing the origin.

For clarity, parallelograms give $f(x+y)=f(x)+f(y)$ for
independent vectors. For dependent nonzero $x,y$ with $x+y\ne0$,
use a vector $z$ outside their line and compute $f(x+y+z)$ in
two ways. This gives additivity in all cases. Writing
$f(bx)=\sigma_x(b)f(x)$ for $b\in\mathbb F_q$ and comparing on
independent $x,y$ and $x+y$ shows that $\sigma_x$ is independent
of $x\ne0$. It is a field automorphism by additivity and
composition of scalar multiplications.

Remove the corresponding Frobenius power and a scalar so that
$f$ is $\mathbb F_q$-linear and $f(1)=1$. For fixed $y\ne0$ the
two linear forms in $x$ given by
$\operatorname{Tr}(f(x)/f(y))$ and $\operatorname{Tr}(x/y)$
agree since their level sets at one agree. Taking $y=1$ and
then $x=1$ shows that $f$ preserves both trace and trace of
the inverse. Outside $\mathbb F_q$ their ratio gives the norm.
Thus any one basis element outside $\mathbb F_q$ can only be
fixed or conjugated. This proves (1).

## 4. Why columns have no quadruples

The following power sums distinguish the two halves of (2).
Write $n=q-1$, $E=\{t\in\mathbb F_{q^2}:t^q+t=1\}$ and
$M=(C^2-C)/2$. For a nonzero integer $j$ not divisible by
$q^2-1$, put

$$
p_j=\sum_{t\in E}t^j,\qquad
b_j=\sum_{\{s,t\}\subset E,\ s\ne t}(st)^j ,
$$

with unordered pairs in the second sum. Equation (3) and
multiplication of ratios give

$$
\sum_{y\ne0} C_{xy}y^{-j}=x^{-j}p_j,\qquad
\sum_{y\ne0} M_{xy}y^{-j}=x^{-j}b_j .
\tag{4}
$$

Indeed the ordered products in $C^2$ with equal factors give
$C$ since squaring permutes $E$. Each unordered pair accounts
for the two orders before dividing by two over the integers.

We need just the following values in characteristic two.

| $j$ | $p_j$ | $b_j$ |
|---|---:|---:|
| $-1,-3$ | 1 | 0 |
| $n,3n,3n+1,4n+1,qn/2-1$ | | 1 |

Here is a verification that avoids dividing in characteristic
two. For positive $j$ use the integer power sums $P_j$ of the
complex roots of $X^q-X-1$. Then $b_j$ is the reduction of
$(P_j^2-P_{2j})/2$ since this expression is the symmetric
polynomial giving the unordered sum. The generating series is

$$
\sum_{j\ge1}P_j z^j=\frac{nz^n+qz^q}{1-z^n-z^q}.
$$

In particular a representation $j=hn+s$, $0\le s\le h$, contributes
$\frac jh\binom hs$ by expanding the denominator. This gives

| $j$ | $P_j$ | $P_{2j}$ |
|---|---:|---:|
| $n,3n$ | $n$ | $n$ |
| $3n+1$ | $3n+1$ | $5(3n+1)$ |
| $4n+1$ | $4n+1$ | $7(4n+1)$ |
| $qn/2-1$ | $0$ | $(qn-2)(q-2)/2$ |

In the last line only $2j$ is represented, with $h=q-1$ and
$s=q-3$. As $8\mid q$ the unordered sums in all four lines are
odd. For the negative exponents use the roots of
$X^q+X^{q-1}+1$, reducing to the inverses of $E$. Their first
six power sums are $(-1)^r$ in degree $r$, by Newton's identities,
giving the other line of the first table.

A set of at most four distinct nonzero field elements cannot
have both its first and third power sums zero unless empty.
Indeed its first and third elementary symmetric functions would
vanish. In odd size this kills the product and in even positive
size the polynomial of the elements is a square.

Suppose there is a column quadruple. Section 1 puts it entirely
in the interior. On the lower rows the columns are transposes
of rows of $J-M-C$ in the first half and $M$ in the second.
The all-ones term contributes zero in (4). Taking $j=-1,-3$
therefore rules out any first-half columns by the preceding
observation.

For the four remaining labels put $u=1/x$. Taking $j=n,3n$
shows that each value of $u^n$ occurs evenly, by cancelling
repetitions and applying the same observation. If there are two
values $a,b$, the equations at $3n+1,4n+1$ have matrix

$$
\begin{pmatrix}a^3&b^3\\a^4&b^4\end{pmatrix}
$$

on the two pair sums of the $u$'s. It is invertible, yet neither
pair sum is zero. If all four have the same value of $u^n$,
the exponents $3n+1,qn/2-1$ give $\sum u=\sum u^{-1}=0$.
Again the first and third elementary symmetric functions vanish.
This final contradiction proves the column assertion.
