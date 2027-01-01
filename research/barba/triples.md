# From a four-row complex array to a 60-block maximum at order 85

At $(v,k,\lambda)=(85,36,15)$ consider a collection of $36$-sets
with every pair meeting in 15 points. We specify the 36 blocks
through a single point and determine **all** possible extensions.

**Theorem.** For the 36 blocks below the further blocks correspond
to sign vectors of length 28 with sum one on each of four groups
of size seven. They can be added together exactly when these short
vectors are orthogonal. The largest extension has **60 blocks**.
Its last 24 blocks correspond to the rows left over in a real
Hadamard matrix of order 28 after four rows with a prescribed
product have been removed.

Every pair of points occurs at most 15 times in this example.
Deleting any one of the last 24 blocks gives 59 blocks passing
the [local integrality test](local.md). The maximum is for this
prescribed family through a point. It does not bound an arbitrary
partial design at order 85.

## 1. The complex ingredient

Put $z=e^{\pi i/3}$, $\omega=z^2$. Use the following $4\times7$
matrix $V$, writing the digit $j$ for $z^j$.

```
3333000
0024300
0204030
0442441
```

Two properties of these four rows will be used.

* $VV^*=7I$, by multiplying rows with $z^2=z-1$.
* If $Vw=0$ and each entry of $w$ is either zero or a sixth root,
  then $w=0$.

For the second assertion, reduce modulo $1-\omega$, so $z=-1$
in $\mathbb F_3$. The columns are four copies of the first column
of $J_4-2I_4$ followed by the other three. The four distinct columns
are independent modulo three since their Gram matrix is $4I$.
Thus the last three entries of $w$ vanish modulo $1-\omega$ and
therefore vanish exactly. The determinant of the first four
columns of $V$ is $3+12z$, proving the assertion.

## 2. The 36 blocks through one point

A sign row describes a block by its negative entries. We want
sum 13 and mutual inner products one. Call the special position
$\infty$. Label the remaining 84 positions

$$
(d,k,t)\in\mathbb Z/4\times\{0,\ldots,6\}\times\mathbb F_3 .
$$

The 28 pairs $(d,k)$ are grouped by a label $b$ modulo four,

$$
b(d,k)=
\begin{cases}
d & k<4,\\
d+k-3 & k\ge4.
\end{cases}
$$

Each group has size seven. Write $s_{ab}=1-2[a=b]$, with
brackets for indicators. For $a\in\mathbb Z/4$ define $u_{adk}$
modulo three by

$$
V_{a-d,k}=s_{a,b(d,k)}\,\omega^{u_{adk}} .
$$

The row indices of $V$ start at zero. This definition is possible
by the displayed signs modulo $1-\omega$.

For $p=(x,y)\in\mathbb F_3^2$ write
$(\ell_0,\ell_1,\ell_2,\ell_3)=(x,y,x+y,x-y)$. Take the rows
$[-1\mid Y]$ where

$$
Y_{a,p}(d,k,t)=s_{a,b(d,k)}(1-2[t=\ell_d(p)+u_{adk}]).
$$

Each row of $Y$ sums to $7\cdot2=14$ by summing over $t$ first.
Each column sums to $3\cdot2=6$. Two different points $p,p'$
in the same row group $a$ agree in one of the four forms, so
the two rows have inner product $7(3-1-1-1)=0$.

For $a\ne a'$ and $d$ fixed, let $c_k=s_{a,b}s_{a',b}$.
By the first property of $V$ the sums of $c_k$ in the three
classes of $u_{adk}-u_{a'dk}$ are equal. Indeed their combination
with coefficients $1,\omega,\omega^2$ vanishes. Thus the sum of
the triple inner products at this $d$ is

$$
-\sum_k c_k+4\sum_{k:\ \ell_d(p)+u_{adk}=\ell_d(p')+u_{a'dk}}c_k
=\tfrac13\sum_k c_k .
$$

Summing over $d$ gives zero since each label $b$ occurs seven
times and the sign matrix on $a,b$ has orthogonal rows. Hence
$YY^T=84I$ and the 36 blocks have the required intersections.

## 3. Why triples become single coordinates

Write another row $[c\mid x^T]$. If $c=-1$ then $Yx=0$, contrary
to $\sum x_i=14$ and the column sums of $Y$. Thus $c=1$,
$\sum x_i=12$ and $Yx=2\mathbf1$.

For fixed $d$ let

$$
w_k=\tfrac12\sum_{t\in\mathbb F_3}x_{dkt}\,\omega^{-t}.
$$

The Fourier coefficient of a sign triple in this normalization
is zero for a constant triple and a sixth root otherwise.
In the equations for $Yx$ at a fixed $a$, multiply by
$\omega^{-\ell_d(p)}$ and sum over $p$. Terms with direction
$d'\ne d$ vanish because $(\ell_d,\ell_{d'})$ takes all nine
pairs of values. For direction $d$ the result is

$$
-12\sum_k s_{a,b(d,k)}\,\omega^{u_{adk}} w_k=0 .
$$

Thus $Vw=0$ and the second property in Section 1 forces $w=0$.
Every triple of $x$ is constant.

Writing its common entry as $f_{dk}$, the equations reduce to

$$
\sum_b s_{ab}\sum_{(d,k):\,b(d,k)=b} f_{dk}=2
\qquad\text{for all }a .
$$

Since the sign matrix is invertible with line sums two, the
four group sums of $f$ must be one. Conversely these sums give
everything required. Two new rows have inner product
$1+3 f^T f'$. This proves the claimed description of all extensions.

## 4. The maximum and the four rows of order 28

The short vectors lie in the space of equal group sums, of
dimension 25. They cannot form an orthogonal basis of it. The
vector of ones belongs to this space, but such a basis would
give $28^2=25\cdot4^2$ by Parseval. Thus at most 24 can be added.

Let three balanced sign rows of a Hadamard matrix of order four
with first row all positive be repeated on the four groups.
They span the orthogonal complement of that space. Together
with any 24 short rows they give 27 orthogonal sign rows of
length 28. The last unit direction, scaled to squared length 28,
is also a sign row, since the missing rank-one Gram matrix
has diagonal one. Orient it as $r$ of positive sum. Parseval gives

$$
(\mathbf1^Tr)^2=28^2-24\cdot4^2=20^2 .
$$

Each group sum in $r$ is five, so there is one exceptional
negative position per group. The product of the three balanced
rows is constant up to sign, giving a four-row product with sum
of absolute value 20.

Conversely take a real Hadamard matrix of order 28 with four
rows whose entrywise product has sum of absolute value 20.
Multiply columns by the product of the first three of these rows.
They now have product one and take the four possible sign triples
equally often by orthogonality. Use these classes as the four
groups and orient the fourth row as $r$. The other 24 rows have
equal group sums, necessarily odd. Their total squared row sums
are $28^2-20^2=24\cdot4^2$. Hence every group sum has absolute
value one. Orienting the rows gives exactly the required vectors.

For explicit input take symmetric circulants of order seven
$A,B,C,D$ with positive positions in row zero respectively

$$
\{0\},\quad\{0,\pm3\},\quad\{0,\pm2\},\quad\{0,\pm1\}.
$$

Then $A^2+B^2+C^2+D^2=28I$. Indeed each nonzero difference occurs
three times among the last three sets taken together. This gives
off-diagonal entries $3+3(7-12)+4\cdot3=0$ in the sum.
The commuting symmetric blocks therefore give a Hadamard matrix

$$
\begin{pmatrix}
 A&B&C&D\\
-B&A&-D&C\\
-C&D&A&-B\\
-D&-C&B&A
\end{pmatrix}.
$$

The first row in each block row gives the required four rows.
Their product is negative at position zero of each block and
positive elsewhere, so it sums to 20. This attains 60 blocks.

## 5. Point pairs and local integrality

In fact the following counts hold for any maximum extension here.
Let $F$ consist of the 24 short rows. At a short position $i=(d,k)$
the column sum in $F$ is $7-5r_i$, since multiplying the transposed
Hadamard by the row sums gives $28\mathbf1$. Thus the number of
negative entries is 11 or 6 according as $r_i=1$ or $-1$. For
distinct short positions $i,j$, the column inner product is
$1-4[b_i=b_j]-r_i r_j$ by subtracting the other four rows of
the Hadamard. Consequently the pair occurs in at most
$5-[b_i=b_j]$ of the 24 blocks.

In $Y$ each position is negative 15 times. Two different positions
of the same triple occur together three times, since their column
inner product is $-12$. In different directions the inner product
is $4[b_i=b_j]$ by independence of the forms. For different $k,k'$
in the same direction the inner product is

$$
-12[b_i=b_j]+12\sum_{a:\ u_{adk}-u_{adk'}=t-t'}
s_{a,b_i}s_{a,b_j}.
$$

The maximum of the signed sum over the three differences is
two for $k,k'<4$, one for exactly one index below four, and
zero when both are at least four. For a direct check the phase
exponents in row order $a-d$ are

$$
\begin{pmatrix}
0&0&0&0&0&0&0\\
0&0&1&2&0&0&0\\
0&1&0&2&0&0&0\\
0&2&2&1&2&2&2
\end{pmatrix}.
$$

Hence the inner product for distinct short positions is at most
12. The pair count in $Y$ is six plus a quarter of that product.
Adding the contribution of the 24 blocks gives at most 14 for
any pair away from $\infty$, including pairs in a single triple.
Each pair involving $\infty$ occurs exactly 15 times.

The deficits at 60 blocks are $0,10,15$. With 25 missing they
share a factor five, which does not divide $36-15=21$.
But deleting any one of the 24 new blocks leaves some position
of deficit 11. Indeed each short row has 12 negatives and only
four positions have $r_i=-1$. Since $\gcd(11,26)=1$, the
[local criterion](local.md) applies at 59 blocks. As in the
[145-point construction](tensor.md), the global obstruction
already holds before this divisibility test detects it.
