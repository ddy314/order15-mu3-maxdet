# The last sign column and two orthogonal families

There is a distinction between prescribing blocks of a design and
prescribing sign columns with no condition on their sums. The
[completion theorem](completion.md) handles blocks. Here we remove
the assumption about the sums and ask how large a determinant the
last column can give.

Let $q\ge2$, $N=2q(q+1)$, $v=N+1$ and suppose $B$ is a $v\times N$
sign matrix satisfying

$$
B^TB=NI_N+J_N. \tag{1}
$$

Put $r=B\mathbf1$. Define the best normalized determinant by

$$
D(B)=\max_{c\in\{\pm1\}^v}\frac{|\det[B\ c]|}{N^{N/2}} .
$$

**Theorem.** We have $D(B)=\sum |r_i|/N$. The remaining column can
give Barba equality if and only if every $|r_i|$ is $2q$ or $2q+2$.
There are gaps below equality.

| $v$ | Either $D(B)$ is at most | Or $D(B)$ equals |
|---:|---:|---:|
| 85 | $74/7$ | 13 |
| 145 | $29/2$ | 17 |

The hypothesis (1) is essential to the scope of this statement.
The table gives no bound on a matrix for which the other columns
do not have this Gram matrix, and makes no claim of sharpness for
the smaller numbers.

The proof gives a construction in the other direction. One can
start with a rectangular orthogonal family, then work inside a
single explicitly determined subspace. In the two rows of the
table, exceeding $71/7$ and $119/9$ respectively without reaching
equality requires a small design on nine points or a configuration
on the edges of $K_5$, described in Section 4.

## 1. The null vector gives the optimal column

Choose $z$ in the left kernel of $B$ with $\|z\|^2=2N^2$.
By (1), $r$ has the same squared length and is an eigenvector
of $BB^T$ of eigenvalue $2N$. The other nonzero eigenvalues
are $N$, so

$$
BB^T=NI_v+\frac{rr^T-zz^T}{2N}. \tag{2}
$$

Every diagonal entry is $N$, hence $|z_i|=|r_i|$. Projecting the
last column onto the left kernel gives

$$
|\det[B\ c]|=\sqrt{\det(B^TB)}\,\frac{|z^Tc|}{\|z\|}
            =N^{N/2}\frac{|z^Tc|}{N}.
$$

Take the signs of $z$, choosing either sign at a zero. This proves
the formula for $D(B)$.

Every $|r_i|$ is even. Summing
$(|r_i|-2q)(|r_i|-2q-2)\ge0$ and using $\sum r_i^2=2N^2$
gives $D(B)\le2q+1$, precisely the normalized Barba bound.
Equality requires and suffices for the stated two values.

## 2. The two families are forced

Negate rows to make $r_i\ge0$. Group them according to $z_i=r_i$
or $z_i=-r_i$, placing zero rows of the sum vector on either side.
Denote the resulting row families by $X,Y$. Both have nonzero
sum vectors, since $z^Tr=0$ forces each to have squared length
$N^2$. By (2) the rows within each family are orthogonal.

Write the two vectors of row sums as $gx,hy$, with $g,h$ their
positive gcds. The integer vectors $x,y$ are nonnegative and
primitive. Because $g^2\|x\|^2=h^2\|y\|^2=N^2$, we can set

$$
a=N/g,\qquad b=N/h,\qquad a\ge b
$$

with $a,b$ integers, interchanging the families if needed. We have

$$
\begin{aligned}
\|x\|^2&=a^2,&\|y\|^2&=b^2,\\
X^Tx&=a\mathbf1,&Y^Ty&=b\mathbf1,\\
XX^T&=NI,&YY^T&=NI,&XY^T&=\frac{N}{ab}xy^T .
\end{aligned} \tag{3}
$$

Indeed $B^Tr=2N\mathbf1$ and $B^Tz=0$ give the second line.
The remaining assertions follow from (2).

All inner products are even. Since the products $x_i y_j$ have
gcd one, $ab$ divides $N/2=q(q+1)$. Also

$$
D(B)=\frac{\sum x_i}{a}+\frac{\sum y_j}{b}\le a+b . \tag{4}
$$

There is a simple test using just the two gcds. **Equality in
Barba's bound holds exactly when $b=q$.** Indeed $b\le q$ by the
divisibility. If $b=q$ then $a=q+1$, since $a\ge q$ and $a\mid q+1$.
The cross coefficient is two. To see the parity consequence below,
for any two sign rows $u,w$ of length $N$ use

$$
u^Tw\equiv\mathbf1^Tu+\mathbf1^Tw\pmod4, \tag{5}
$$

by counting negative entries and using $4\mid N$.
The row sums in each family are constant modulo four.
If $N/(ab)\equiv2\bmod4$, some cross product is two modulo four,
so all are, and **every** $x_i,y_j$ is odd. In particular for
$b=q$ all are one since $a^2+b^2=v$. Conversely in the equality
case of Section 1, the two possible row sums are distinct modulo
four, both occur by the sum of squares, and (5) separates them
into the two families. Thus $b=q$.

At equality the missing column is positive on $X$ and negative
on $Y$, up to a common sign and undoing the row signs. Its inner
products with the old columns are all one by (3).

## 3. The determinant gaps

Here are details of the integer bounds, so the gaps can be checked
without enumerating matrices. If $b=1$, Cauchy–Schwarz gives
$D(B)\le1+\sqrt N$. For $N=84$ we can sharpen this to 10.
The nonzero part of $y$ is a single one, leaving 84 rows in $X$
after moving any zero sums there. Their sums are all zero or all
two modulo four. In the first case sum $(r_i-8)(r_i-12)\ge0$
on $X$, in the second sum $(r_i-6)(r_i-10)\ge0$. Both give
$\sum_X r_i\le9N$.

For $b=2$ the positive part of $y$ consists of four ones by
primitivity. For $b=3$ it consists of nine ones or a two and
five ones. Indeed the additional primitive partition of nine
into nonzero squares would give $(2,2,1)$. The equation
$Y^Ty=3\mathbf1$ would make the first two rows identical.
Move every zero sum to $X$.

The table below lists all pairs still capable of exceeding $71/7$
at order 85 or $119/9$ at order 145, also including the pair at
the threshold in each case. The equality pair is omitted.

| $N$ | $(a,b)$ | Number of rows in $Y$ | Bound for $\sum x_i$ | Bound for $D(B)$ |
|---:|---:|---:|---:|---:|
| 84 | $(21,2)$ | 4 | 171 | $71/7$ |
| 84 | $(14,3)$ | 9 | 106 | $74/7$ |
| 144 | $(18,2)$ | 4 | 202 | $119/9$ |
| 144 | $(24,3)$ | 9 | 246 | $53/4$ |
| 144 | $(12,3)$ | 9 | 138 | $29/2$ |
| 144 | $(12,3)$ | 6 | 140 | $14$ |

To check the list, take $2\le b<q$, $b\le a$ and $ab\mid N/2$,
and use (4). At 84 only $b=2,3$ remain. At 144 the possible
$b$ are $2,3,4,6$. When $N/(ab)$ is two modulo four, (5)
requires exactly one of $g,h$ to be two modulo four.
This removes $(36,2),(12,2),(18,4),(12,6)$ at 144. All other omitted
pairs have $a+b$ below the relevant threshold.

For the sums in the table, let $m$ count the rows in $X$.
When $N/(ab)=2$ all entries are odd. Summing
$(x_i-1)(x_i-3)\ge0$ gives $4\sum x_i\le a^2+3m$.
Otherwise use $(x_i-1)(x_i-2)\ge0$ to get
$3\sum x_i\le a^2+2m$. In both cases
$\sum x_i\equiv a^2\bmod2$. These inequalities give the table.

## 4. From the smaller family to a construction

Conversely start with any $s$ orthogonal sign rows $Y$ of length
$N$ and a vector $y$ with $\|y\|^2=b^2$, $Y^Ty=b\mathbf1$.
For the other $N+1-s$ rows choose an orthogonal sign basis of

$$
S=\{u\in\mathbb R^N:Yu\in\mathbb R y\}.
$$

This space has dimension $N+1-s$. The projection onto it is
$I-Y^TY/N+J/N$, by splitting off the line of ones from the row
space of $Y$. Thus $X^TX+Y^TY=NI+J$, proving (1).
The preceding argument recovers every solution in this way.

For $b=1$ the smaller family is just an all-ones row, and $X$
is Hadamard. For $b=2$ each column of $Y$ has one negative sign
in four positions. Each position occurs $N/4$ times. Replacing
these four patterns by the three balanced sign rows of a Hadamard
matrix of order four on the same four classes gives a Hadamard
matrix of order $N$ together with $X$. This recovers the formula
$2+\sum_X r_i/N$ of
[Orrick and Solomon, Theorem 3.1](https://arxiv.org/pdf/math/0311292#page=8).

For $b=3$ the two possibilities have concrete descriptions.

* For nine ones, each column has three negative signs. They form
  a $2$-$(9,3,N/12)$ design, allowing repeated triples. Indeed each
  point occurs $N/3$ times by (3), and orthogonality gives the pair
  count. One choice is to repeat the affine plane on nine points
  $N/12$ times.
* For a two and five ones, a column has either the first sign
  negative and all others positive, or a negative pair among the
  last five signs and no other negatives. The first type occurs
  $N/6$ times. Each edge of $K_5$ occurs $N/12$ times by the
  same pair count.

Both recipes give the required $Y$ whenever $12\mid N$, by reversing
the counts. They leave the orthogonal sign basis of $S$ to construct.
For $N=84$ the [order-85 construction](order85.md) supplies such
a basis for seven copies of the affine plane and gives $D(B)=73/7$.

## 5. Starting with the even parameter

For equality let $b$ be the even member of $\{q,q+1\}$ and let
$a$ be the other one, dropping the ordering convention in (3).
Choose $b^2$ orthogonal sign rows $Y$ of length $N=2ab$ with
$Y^T\mathbf1=b\mathbf1$. The following suffices for equality.
Find **any $a^2-7$ mutually orthogonal sign vectors** in

$$
S=\{u:Yu\in\mathbb R\mathbf1\}.
$$

Indeed $Y\mathbf1=2a\mathbf1$ by orthogonality. For a sign
vector $u$ in $S$ write $Yu=2t\mathbf1$, with $t$ integral
since $N$ is even. Then $\sum u_i=2bt$ by the column sums of $Y$.
Equation (5) gives $2t\equiv2a+2bt\equiv2\bmod4$, so $t$ is odd.
Bessel's inequality for the vector of ones gives $\sum t^2\le a^2$
over the orthogonal vectors. Thus every $t$ has absolute value one.
Orient each vector for $t=1$. Adjoin a leading sign $2q+1-2b$
to these vectors and the opposite sign to the rows of $Y$. The
resulting rows have sum $2q+1$ and mutual inner products one.
The [completion theorem](completion.md) supplies the final seven.

This asks for 42 vectors after 36 rows at order 85, or 74 after
64 rows at order 145. A full design always provides the two
families by Section 2. The [tensor example](tensor.md) illustrates
the consequences of starting with the other family at 145.
