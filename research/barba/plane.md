# A projective plane gives half the blocks and a sparse completion problem

Put $m=q(q+1)$ and $v=2m+1$. A sign row of length $v$ and sum
$2q+1$ encodes a block of size $q^2$ by its negative entries.
Two such blocks meet in $q(q-1)/2$ points exactly when the
corresponding rows have inner product one.

**Construction.** For every prime power $q$ we give $m+1$ blocks.
For any one of the starting arrays below, the remaining $m$ blocks
are equivalent to an orthogonal basis of integral vectors of squared
length $q$ in dimension $m$, subject to a linear congruence and an
orientation. The congruence forces the alphabet. The
[completion theorem](completion.md) allows us to stop seven rows
short of a basis.

For odd prime powers a [choice adapted to the affine lines](permutations.md)
gives all completions of that starting array by permutation matrices.
For even prime powers the projective construction still applies.
At 145 it gives 73 blocks and reduces extension to 65 orthogonal
vectors of weight eight on 72 coordinates. It does not show that
these vectors exist for the proposed array.

## 1. The starting array

Let $P$ be the point by line incidence matrix of a projective plane
of order $q$. It has order $m+1$, has line sums $q+1$, and satisfies
$PP^T=P^TP=qI+J$. Let $W$ be a weighing matrix with

$$
WW^T=q^2 I,\qquad W_{ij}\in\{0,1,-1\},\qquad W_{ij}^2=1-P_{ij}.
$$

Choose a line and order it first. Sign the rows of $W$ so that its
first column is nonnegative. Write

$$
P=[h\ C],\qquad W=[w\ D],\qquad w=\mathbf1-h .
$$

Thus $h$ marks the $q+1$ points at infinity and $w$ the $q^2$ affine
points. Use the $m+1$ rows

$$
B=[\,h-w\ \mid\ C+D\ \mid\ C-D\,]. \tag{1}
$$

The disjoint supports give signs. The row sums are $2q+1$ since
$C\mathbf1=(q+1)\mathbf1-h$. Also

$$
BB^T=(h-w)(h-w)^T+2(CC^T+DD^T)=2mI+J,
$$

as $CC^T=qI+J-hh^T$ and $DD^T=q^2I-ww^T$.

### Explicit input for every prime power

We include the short construction of the weighing matrix to make
the data reproducible. For background see
[Seberry Wallis and Whiteman](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F49E4AA479613DD1CBA16713F3FA7EDA/S0004972700024096a.pdf#page=5)
and the [circulant squaring formula](https://documents.uow.edu.au/~jennie/WEBPDF/1997_06.pdf#page=10).

Let $E$ be a planar difference set in the cyclic group of order
$m+1$. Thus $|E|=q+1$ and each nonzero group element is a difference
of two members in exactly one ordered way. Such a set comes from
$\mathbb F_{q^3}^{\,*}/\mathbb F_q^{\,*}$ by taking the one-dimensional
subspaces inside a fixed plane over $\mathbb F_q$. A nonscalar
multiplier cannot fix the plane since it generates the full field
as an algebra. Two distinct planes intersect in one dimension,
which proves the difference property.

Write $M_{ij}=\mathbf1_{i-j\in E}$. Take

$$
W=M^2-J,\qquad P_{ij}=\mathbf1_{i-j\in 2E},\qquad
2E=\{2e:e\in E\}.
$$

In the convolution of $E$ with itself the only coincidences of sums
are interchanges of the summands, by uniqueness of differences.
Thus $W$ is zero on the doubles and has sign entries elsewhere.
Doubling is invertible since $m+1$ is odd, so $P$ is again a plane
incidence matrix. The equality $MM^T=M^TM=qI+J$ gives
$WW^T=(qI+J)^2-2(q+1)^2J+(m+1)J=q^2I$.

For $q=8$ one can take, modulo 73,

$$
E=\{17,33,34,45,53,59,63,66,68\}.
$$

For a check, the 36 unordered differences up to sign give $1$ through
$36$ exactly once. Use line zero in (1).

## 2. The sparse test

Compute the square matrix $R=C^T D$ of order $m$. We have

$$
RR^T=q^2 C^TC-C^Tww^TC=q^3 I
$$

because $C^TC=qI+J$ and $C^Tw=q\mathbf1$.

**Theorem.** The blocks that can be added to (1) are in bijection
with the vectors $b\in\mathbb Z^m$ satisfying

$$
b^T b=q,\qquad
(qI-R)b\equiv q\mathbf1\pmod {2q},\qquad
\mathbf1^T Rb=-q^2. \tag{2}
$$

Two such blocks have the required intersection exactly when their
vectors are orthogonal. In particular a full extension is equivalent
to a weighing matrix of order $m$ and weight $q$ whose rows satisfy
the last two conditions of (2).

**Proof.** Write a proposed additional row as
$[\,c\mid (a+b)^T\mid(a-b)^T\,]$. Its two halves are signs, so
$a,b$ are integral with disjoint supports. Inner products one
with (1) require

$$
Ca+Db=\begin{cases} w & c=1,\\ h & c=-1.\end{cases}
$$

Pairing with $w$ gives $q\sum a_i$ on the left. For $c=-1$ the
right side gives zero whereas the row sum requires $\sum a_i=q+1$.
Thus $c=1$, $\sum a_i=q$, and multiplication by $C^T$ gives
$a=-Rb/q$. We have $\|a\|^2=q\|b\|^2$ and
$\|a\|^2+\|b\|^2=m$, so $\|b\|^2=q$. The parity of $a+b$ and
the sum of $a$ are precisely the two remaining conditions.

Conversely set $a=-Rb/q$. The congruence makes $a$ integral and
both $a+b,a-b$ odd in every coordinate. Their combined squared
length is $2(q+1)q=2m$. All entries therefore have absolute value
one. This also proves that $b$ has exactly $q$ entries equal to
$\pm1$ and all others zero.

The sum condition gives $\sum a_i=q$. The vector $Ca+Db-w$ is
perpendicular to $C$ by $C^TC=qI+J$ and to $w$ by $D^Tw=0$.
The columns of $C$ together with $w$ span, since $C$ has rank $m$
and $w-qh$ is a nonzero vector perpendicular to $C$ but not to $w$.
This proves the required inner products with (1). Finally two new
rows have inner product $1+2(q+1)b^Tb'$ by $R^TR=q^3I$.
This proves the bijection and the compatibility assertion.

### A small example

Take $q=2$, $E=\{1,2,4\}$ modulo seven and line order
$(0,4,6,1,5,2,3)$. Leave the signs of $W$ unchanged at infinity.
Then

$$
\frac R2=\begin{pmatrix}
0&0&0&0&1&1\\
0&0&-1&1&0&0\\
1&1&0&0&0&0\\
0&0&0&0&-1&1\\
0&0&1&1&0&0\\
-1&1&0&0&0&0
\end{pmatrix}.
$$

Take both $e_i+e_{i+3}$ and $e_i-e_{i+3}$ for $1\le i\le3$.
They are orthogonal, and $-Rb/2$ has four sign entries off
the support of $b$, with sum of absolute value two. Orient
each $b$ for positive sum of $-Rb/2$. This completes the
13-point design.

## 3. When the orientation follows automatically

For **even** $q$ it suffices to impose just the norm and congruence
in (2) on a set of at least $m-7$ orthogonal vectors. Each vector
can then be oriented to give the last equation.

Indeed for a vector passing these two tests the same perpendicularity
calculation gives
$Ca+Db=t w$ with $t=(\sum a_i)/q$, an integer.
The row $[(a+b)^T\mid(a-b)^T]$ has sum $2qt$ and inner product
$2t$ with the corresponding part of each affine row of (1).
The latter has sum $2(q+1)$. The inner product of two sign rows
of length divisible by four is congruent to the sum of their
two row sums modulo four. Hence $t$ is odd when $q$ is even.

The affine rows on the last $2m$ positions are orthogonal of
squared length $2m$. The same holds for the $q+1$ rows at infinity
and the new rows **together**, since $Ca+Db=t w$ vanishes at infinity.
Project the all-ones vector onto this latter orthogonal family.
Bessel's inequality gives

$$
(q+1)(2q)^2+\sum_b(2qt_b)^2\le (2m)^2,\qquad
\sum_b t_b^2\le m .
$$

An odd value of absolute value at least three would cost eight
above the minimum, impossible with at most seven missing.
Choose signs to make every $t_b=1$. Now (2) holds, and the
[seven-block guarantee](completion.md) finishes the design.

The tests are specific to the chosen initial blocks. A failure for
one particular weighing matrix would not decide the unrestricted
Barba problem.
