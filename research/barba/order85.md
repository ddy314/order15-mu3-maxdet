# A determinant of $4599\cdot21^{40}\cdot2^{84}$ at order 85

**Theorem.** There is an explicit real sign matrix of order 85
with absolute determinant

$$
\boxed{\frac{73}{7}\,84^{42}=4599\cdot21^{40}\cdot2^{84}.}
$$

This improves the [record of Orrick and Solomon listed for order
85](https://leapsinbounds.org/constants/hadamard-maxdet-85/)
from $4509$ to $4599$ in the same units. The Barba upper bound
is $13\cdot84^{42}$, or $5733$ in these units.

There is also a sharp bound with just one row prescribed.
Among matrices whose first 84 columns have Gram $84I+J$, if
**one row on those columns has absolute sum 30**, the displayed
determinant is the largest possible. Section 5 proves this even
when all 84 other rows and the last column are free to change.

We construct the first 84 columns with Gram $84I+J$. The
[orthogonal families criterion](last-column.md) suggests using
nine rows from the affine plane of order three. Their orthogonal
complement, after keeping the constant line, has dimension 76.
The key is to split the 84 positions into four sets of 21 and use
a matrix of order seven in each of the three Fourier modes
within a set. The nonconstant modes use sixth roots of unity.
The constant mode uses a binary character table.

## 1. The required Gram matrix on 21 positions

Split the columns into four directions, three lines per direction
and seven copies per line. Let $Y$ have nine rows indexed by
$(x,y)\in\mathbb F_3^2$. In the four directions use the forms

$$
y,\quad x,\quad x+y,\quad x+2y.
$$

In a column for the line with value $h\in\mathbb F_3$, put $-1$
at points with that value and $+1$ elsewhere. Each row sums to
28. Two distinct points agree in one direction, so $YY^T=84I$.
The column products are 9 on the same line, $-3$ on distinct
parallel lines, and 1 across directions. Hence

$$
84I_{84}+J_{84}-Y^TY=I_4\otimes G,\qquad
G=84I_{21}-12(I_3\otimes J_7)+4J_{21}.
$$

It remains to give 76 sign rows $X$ with $X^TX=I_4\otimes G$.
Since $G$ kills the two contrasts of the three lines, it has rank
19. Seek two sign arrays $A,B$ of size $19\times21$ such that

$$
A^TA+3B^TB=G,\qquad A^TB=B^TA. \tag{1}
$$

Indeed put

$$
E=\begin{pmatrix}
0&-1&-1&-1\\
1&0&-1&1\\
1&1&0&-1\\
1&-1&1&0
\end{pmatrix},
\qquad s=(1,1,1,-1)^T.
$$

As $E^T=-E$ and $E^TE=3I_4$, the sign matrix

$$
X=(I_4\otimes A+E\otimes B)(\operatorname{diag}(s)\otimes I_{21})
\tag{2}
$$

has exactly the required Gram matrix. The last sign change in
(2) will control the excess.

## 2. Two small arrays

Number the seven indices from 0 to 6. Write $S=J_7-2I_7$.
Let $T$ have entries $(-1)^{u\cdot v}$, with the nonzero binary
triples $u,v$ in the order of the integers 1 through 7 in binary.
Both matrices are symmetric and they commute, since $T$ has
line sums $-1$. Write $D$ for the diagonal matrix with diagonal
the first row of $S$ and set

$$
\Sigma=SD,\qquad \Theta=TD.
$$

Thus $\Sigma$ has first row all ones. Character orthogonality gives

$$
\Sigma^T\Sigma=D(4I+3J)D,\qquad
\Theta^T\Theta=D(8I-J)D,\qquad
\Theta^T\Sigma=\Sigma^T\Theta.
$$

In particular $9\Theta^T\Theta+3\Sigma^T\Sigma=84I_7$.

For $\omega=\exp(2\pi i/3)$ define
$P_{ik}=\Sigma_{ik}\omega^{p_{ik}}$ using

$$
p=\begin{pmatrix}
0&0&0&0&0&0&0\\
0&0&0&0&0&1&2\\
0&0&0&0&1&0&2\\
0&0&0&2&2&2&1\\
0&0&1&2&1&1&0\\
0&1&0&2&1&1&0\\
0&2&2&1&0&0&2
\end{pmatrix}.
$$

Here $PP^*=7I$. A small check directly on the displayed array
suffices. For any two different rows $i,j$, the counts of
$p_{ik}-p_{jk}$ in residues $0,1,2$, weighted by
$\Sigma_{ik}\Sigma_{jk}$, are $(1,1,1)$. Equivalently, start
with the ordinary counts and subtract two at each of the
residues in columns $i$ and $j$, counting both even if equal.
The weighted sum vanishes by $1+\omega+\omega^2=0$.
Deleting row zero gives a matrix $P'$ satisfying
$(P')^*P'=7I-J$.

## 3. Producing 76 rows

Index the 21 columns by $(h,k)$ with $h\in\mathbb Z/3$ and
$0\le k\le6$. Index the 19 rows by a special symbol $*$ and
$(j,i)$ with $j\in\mathbb Z/3$ and $1\le i\le6$. Set

$$
\begin{aligned}
 A_{*,(h,k)}&=1,&
 B_{*,(h,k)}&=\Theta_{0k},\\
 A_{(j,i),(h,k)}&=\Theta_{ik},&
 B_{(j,i),(h,k)}&=\Sigma_{ik}
       \big(2[\,h-j=p_{ik}\,]-1\big).
\end{aligned} \tag{3}
$$

We verify (1) on the three orthogonal Fourier modes in $h$,
using the same modes in $j$ in the range. The special row
belongs to the constant mode. Use unit vectors for the modes.

On the two nonconstant modes $A$ is zero and $B$ acts by $2P'$
and its conjugate. Indeed for mode $\omega^h$ the single
distinguished position contributes $2\omega^{j+p_{ik}}$.
Thus $3B^TB$ acts by $12(7I-J)$ as required, and the mixed
product vanishes.

On the constant mode, with subscript 0 for row zero and a prime
for its deletion, the two matrices act by

$$
A_c=\begin{pmatrix}\sqrt3\,\Sigma_0\\3\Theta'\end{pmatrix},
\qquad
B_c=\begin{pmatrix}\sqrt3\,\Theta_0\\-\Sigma'\end{pmatrix}.
$$

Now $A_c^TA_c+3B_c^TB_c=9\Theta^T\Theta+3\Sigma^T\Sigma=84I$,
the constant part of $G$. Also

$$
A_c^TB_c
 =3(\Sigma_0^T\Theta_0+\Theta_0^T\Sigma_0-\Theta^T\Sigma)
$$

is symmetric. This proves (1). Consequently $K=\binom{X}{Y}$
satisfies $K^TK=84I+J$.

## 4. The last column

We have $Es=(-1,-1,3,1)^T$. The row sums of $\Theta$ are
$(1,-3,1,-3,1,-3,1)$, while those of $\Sigma$ are
$(7,3,3,3,3,3,3)$. The four special rows of (2) have sums
$3(7s+Es)$, namely $18,18,30,-18$. For each $(j,i)$ the other
four sums are $3(d_i s-Es)$, with $d_i$ the corresponding row
sum of $\Theta$. Thus the absolute row sums of $X$ are

| Absolute sum | 6 | 18 | 30 |
|---|---:|---:|---:|
| Multiplicity | 63 | 12 | 1 |

Take $z=\binom{X\mathbf1}{-Y\mathbf1}$ and append the column
$c=\operatorname{sign}(z)$ to $K$. Both $X^TX$ and $Y^TY$
take $\mathbf1$ to $84\mathbf1$, so $K^Tz=0$ and
$\|z\|^2=2\cdot84^2$. Projecting the last column onto this
one-dimensional orthogonal complement gives

$$
\begin{aligned}
|\det[K\ c]|
&=\sqrt{\det(84I+J)}\,\frac{\|z\|_1}{\|z\|}\\
&=84^{42}\frac{63\cdot6+12\cdot18+30+9\cdot28}{84}
 =\frac{73}{7}\,84^{42}.
\end{aligned}
$$

## 5. A sharp bound from a single row

Let $B$ be any $85\times84$ sign matrix with $B^TB=84I+J$.
Suppose no last column gives Barba equality. For an arbitrary
sign column $c$ write $d=|\det[B\ c]|/84^{42}$. We claim that

$$
d>71/7\quad\Longrightarrow\quad
d\in\{72/7,73/7,74/7\}.
$$

In units of $21^{40}2^{84}$ these values are $4536,4599,4662$.
The first two occur here. For $4536$ choose a row of $X$ of
absolute sum 6 in Section 4 and reverse its entry in column 85.

Indeed the maximum over last columns is at least $d$. By the
[last-column theorem, Sections 2 and 3](last-column.md), above
$71/7$ the only remaining pair is $(a,b)=(14,3)$. Nine absolute
row sums of $B$ are 28 and the other 76 are $6u_i$ with $u_i$
positive odd integers satisfying $\sum_i u_i^2=196$. Put

$$
T=\sum_{i=1}^{76}\binom{(u_i-1)/2}{2}.
$$

Summing $(u_i-1)(u_i-3)$ gives
$8T=196-4\sum_i u_i+3\cdot76$, so $\sum_i u_i=106-2T$.
Choose the overall sign of $c$ to have nonnegative inner product with
the null vector of Section 1 of the last-column theorem. Where
$c$ disagrees with the signs of this vector, let $L$ be the sum
of the corresponding $u_i$ in the 76 rows and $M$ the number
of disagreements in the nine rows. The projection formula gives

$$
d=\frac{6(106-2T)+9\cdot28-12L-56M}{84}
  =\frac{74-T-L}{7}-\frac{2M}{3}.
$$

Thus $d>71/7$ forces $M=0$ and $T+L\le2$, proving the claim.
The value $74/7$ requires $T=L=M=0$, hence exactly 61 absolute
sums of 6 and 15 of 18 in the 76 rows. Conversely those counts
and nine absolute sums of 28 suffice with an optimal last column.

Now an absolute sum of 30 rules out Barba completion, which
requires sums of absolute value 12 or 14. It gives $u_i=5$
and contributes one to $T$ whenever $d>71/7$. Hence $d\le73/7$.
Section 4 attains this for any prescribed sign row of absolute
sum 30. Permute the rows and the first 84 columns and change
the row sign if necessary.

This also explains the role of the four special rows in (2).
For **any** direction signs $s$, the four odd integers
$s_i(Es)_i$ have sum zero and squared sum 12. Up to permutation
they are $(-1,-1,-1,3)$ or $(1,1,1,-3)$. The special sums
$3(7s+Es)$ therefore include an absolute sum of 30 or 24.
The latter excludes both Barba completion and $d>71/7$ by
the same argument. Keeping just these four rows already
prevents any improvement by changing the phases in (3), even
independently in different blocks, while preserving the Gram.
