# A sharp upper bound for the smallest positive Gram determinant

For a finite spanning family of vectors in a complex inner-product
space of dimension $k$, call a set of $k$ indices a **basis** if
the corresponding vectors are linearly independent. The determinant
of their Gram matrix is the squared volume of the basis. We ask how
large the smallest such squared volume can be when all vectors have the same
length.

The vector matroid of a family of nonzero vectors is **connected**
if one cannot partition the indices into two nonempty sets whose
spans form a direct sum. The summands need not be orthogonal in this
definition. Repeated vectors and parallel vectors are allowed.

**Theorem.** Let $k\ge 2$ and let $v_1,\ldots,v_n$ span a complex
inner-product space of dimension $k$. Suppose the vector matroid is
connected and $\|v_i\|^2=k$ for every $i$. Then some basis $I$ satisfies
$$
 0<\det\big(\langle v_i,v_j\rangle\big)_{i,j\in I}
 \le (k+1)^{k-1}.                                               \tag{1}
$$
The smallest positive determinant equals $(k+1)^{k-1}$ precisely when
the family occupies exactly the $k+1$ lines through the vertices of
a regular simplex centred at the origin. More explicitly, after
choosing one vector on each line and multiplying by scalars of
modulus one, their Gram matrix is $(k+1)I_{k+1}-J_{k+1}$, where
$J$ denotes an all-ones matrix. The multiplicities of the lines
can be arbitrary positive integers.

The theorem holds over the reals as well, with signs in place of
unit complex scalars. Section 4 gives the application to tight
frames, Section 5 a dimension-free gap of three percent for extra
lines. See [the arithmetic application](partial-volume.md) for
the bound on orthogonal ternary rows.

## 1. A basis of minimum volume

Divide all vectors by $\sqrt k$ and set
$$
 h(q)=\frac{(q+1)^{q-1}}{q^q},\qquad q\ge1 .
$$
We will bound the smallest positive Gram determinant of this
unit-vector family by $h(k)$.

Choose a basis of minimum volume, and let $B$ be the matrix whose
columns are its vectors $b_1,\ldots,b_k$ in orthonormal coordinates.
Write each vector of the family as $w=Bc$. Every nonzero coefficient
of $c$ has modulus at least one. Indeed, replacing $b_i$ by $w$
multiplies the determinant of the basis matrix by $c_i$.

For this basis make a graph on $\{1,\ldots,k\}$. Join two indices
when some coefficient vector $c$ has both indices in its support.
This graph is connected. Otherwise, every vector of the family lies
in the span of one component, and these spans form a direct sum
since they are spanned by disjoint subsets of a basis. Conversely,
if the family admits a direct-sum partition, the basis vectors in
each summand must span that summand. Every coefficient support is
then confined to one summand and the graph is disconnected.

Define
$$
 x=\min\left\{\|Bd\|^2:
 |\operatorname{supp}d|\ge2,\quad
 |d_i|\ge1\ \text{whenever }d_i\ne0\right\}.
$$
The admissible set is closed and the minimum is attained because
$B$ is invertible. We have $0<x\le1$ since some family vector has
coefficient support of size at least two. In particular, any
sum over a nonempty subset of the nonzero terms in
$w=\sum_i c_i b_i$ has squared norm at least $x$. This also holds
for a single term by the coefficient bound.

## 2. Adding basis vectors in groups

Write $G_S$ for the Gram matrix of the $b_i$ with $i\in S$.
Begin with the support $S$ of a minimizer $d$ in Section 1 and
put $s=|S|\ge2$. The smallest eigenvalue of $G_S$ is at most
$x/\|d\|^2\le x/s$. Its trace is $s$. Applying the arithmetic-geometric
mean inequality to the other $s-1$ eigenvalues gives
$$
 \det G_S \le \frac{x}{s}
                  \left(\frac{s-x/s}{s-1}\right)^{s-1}.       \tag{2}
$$
Here $\lambda((s-\lambda)/(s-1))^{s-1}$ is increasing for
$0\le\lambda\le1$.

Whenever $S$ is still proper, connectedness supplies a vector
$w=Bc$ whose coefficient support meets both $S$ and its complement.
Let $J$ be the part of that support outside $S$, with $p=|J|\ge1$.
Project orthogonally off the span of $b_i$ for $i\in S$, writing
$\Pi$ for this projection. Put
$$
 y_i=\Pi b_i\quad(i\in J),\qquad
 y=\Pi w=\sum_{i\in J}c_i y_i,\qquad
 L=1+\sum_{i\in J}|c_i|^2\ge p+1 .
$$
The projected vectors $y_i$ are independent. By the Schur complement
their Gram determinant is the factor $\det G_{S\cup J}/\det G_S$.

The old part $w-\sum_{i\in J}c_i b_i$ is a sum of nonzero terms
and lies in the kernel of $\Pi$. Consequently
$$
 \begin{aligned}
 x&\le \left\|(I-\Pi)w-\sum_{i\in J}c_i(I-\Pi)b_i\right\|^2\\
  &\le L\left(p+1-\|y\|^2-\sum_{i\in J}\|y_i\|^2\right)
 \end{aligned}
$$
by Cauchy–Schwarz. On the $p$-dimensional span of the $y_i$,
the positive operator $yy^*+\sum_{i\in J}y_i y_i^*$ thus has
trace at most $p+1-x/L$. Its determinant is $L$ times the Gram
determinant of the $y_i$, since in orthonormal coordinates this
operator is $Y(I+c_Jc_J^*)Y^*$ with $Y$ the matrix of these columns.
It follows that
$$
 \frac{\det G_{S\cup J}}{\det G_S}
 \le \frac1L\left(\frac{p+1-x/L}{p}\right)^p
 \le \frac1{p+1}\left(\frac{p+1-x/(p+1)}{p}\right)^p .        \tag{3}
$$
The middle expression decreases for $L\ge p+1$, as its logarithmic
derivative has the sign of $x-L$.

Enlarge $S$ by $J$ and continue until all the basis vectors have
been included.

## 3. Multiplying the bounds and determining equality

Let $a_1=s-1$ for the initial set and let $a_2,\ldots,a_r$ be
the successive values of $p$ in (3). These positive integers sum
to $k-1$. Equations (2) and (3) give
$$
 \det(B^*B)\le x\prod_{i=1}^r
 \left[
 h(a_i+1)
 \left(1+\frac{1-x}{a_i(a_i+2)}\right)^{a_i}
 \right].                                                     \tag{4}
$$
For every integer $a\ge1$ and $0\le u\le1$,
$$
 \left(1+\frac{u}{a(a+2)}\right)^a\le 1+\frac{u}{3}.
$$
This is equality for $a=1$. For $a\ge2$ the left side is at most
$\exp(u/4)\le1+u/3$ by convexity and $\exp(1/4)<4/3$.

Next,
$$
  (\log h)''(q)=\frac{q-1}{q(q+1)^2}\ge0 .
$$
For fixed sum the product of the $h(a_i+1)$ is therefore at most
$h(2)^{r-1}h(k-r+1)$. Indeed, transferring one unit from a smaller
$a_i>1$ to a larger or equal one cannot decrease the product.
Also $h(q)/h(q+r-1)$ is nonincreasing for $q\ge2$, by the same
convexity. Taking $q=k-r+1\ge2$ gives
$$
 \frac{\prod_i h(a_i+1)}{h(k)}
 \le \frac{h(2)^r}{h(r+1)} .
$$
Substituting into (4), and using $h(2)=3/4$, proves
$$
 \frac{\det(B^*B)}{h(k)}
 \le \frac{x(1-x/4)^r}{h(r+1)}
 \le 1 .                                                      \tag{5}
$$
For $r=1$ the last bound follows by monotonicity on $[0,1]$,
with equality only at $x=1$. For $r\ge2$ the maximum of the
numerator on $[0,4]$ is $4r^r/(r+1)^{r+1}$, attained only at
$4/(r+1)$. This point is outside $[0,1]$ when $r=2$, and
$(1+2/r)^r\ge4$ with strict inequality when $r>2$ by the binomial
expansion. Thus (5) is strict for every $r\ge2$.

Equality requires $r=1$, $s=k$ and $x=1$. In (2) the minimum
eigenvalue must be $1/k$, the other eigenvalues $(k+1)/k$,
and the minimizing vector $d$ must be an eigenvector with all
entries of modulus one. Rephase the basis to make this eigenvector
all ones. Then
$$
 B^*B=\frac{(k+1)I_k-J_k}{k}.
$$
For any vector $w=Bc$ of the unit-vector family, with
$t=|\operatorname{supp}c|$, the coefficient bound still holds.
Therefore
$$
 1=\|Bc\|^2
   =\frac{(k+1)\|c\|^2-|\sum_i c_i|^2}{k}
   \ge\frac{t(k+1-t)}{k}.
$$
Thus $t=1$ or $t=k$. In the latter case all coefficients are equal
and have modulus one. Connectedness forces this last line to occur.
Choosing $-\sum_i b_i$ on that line and restoring the original
lengths gives the simplex Gram in the theorem. Conversely any
basis from these lines has determinant $(k+1)^{k-1}$ after restoring
the lengths, and the simplex relation makes the family connected.

## 4. Tight frames and orthogonal ternary rows

A family of nonzero vectors with $\sum_i v_i v_i^*=\lambda I$,
$\lambda>0$, is a tight frame. For a finite tight frame the
direct-sum obstruction to connectedness is exactly an orthogonal
splitting. In fact, if the family is partitioned between complementary
spans $V,W$ then for any $u\in W^\perp$ the frame identity expresses
$\lambda u$ as a linear combination of vectors in $V$. Hence
$W^\perp\subset V$, and dimensions give equality.

In particular, (1) applies to every equal-norm tight frame without
an orthogonal splitting, after scaling the squared lengths to $k$.
In the equality case all simplex lines have equal multiplicity.
To see this, test the frame identity on a unit vector along line
$i$ of multiplicity $m_i$. It gives
$\lambda=k m_i+(n-m_i)/k$, independent of $i$. Conversely, equal
multiplicities on the simplex lines give a tight frame by its Gram
matrix.

More generally, split any finite tight frame of nonzero vectors
repeatedly into orthogonal components admitting no further
splitting. If their dimensions are $k_1,\ldots,k_b$, then
$$
 \min_{I\ \mathrm{basis}}
 \frac{\det\big(\langle v_i,v_j\rangle\big)_{i,j\in I}}
      {\prod_{i\in I}\|v_i\|^2}
 \le \prod_{a=1}^b h(k_a).
$$
Indeed, normalization to unit length preserves connectedness in
each component. Choose a minimum-volume normalized basis there,
using $h(1)=1$ for lines. The product is attained exactly when
every component of dimension at least two is a simplex line
family. For unequal vector lengths, the same test of the frame
identity shows that the sum of the squared lengths on each
simplex line is constant within that component.

When all squared lengths are $k$, the bound on the minimum
positive Gram determinant is $k^k\prod_{a=1}^b h(k_a)$.
A component of dimension $k_a$ contains $nk_a/k$ vectors, by
taking the trace of the frame identity there.

Finally let $3\mid n$, $1\le k\le n$, and let $B_0$ consist of $n-k$ mutually
orthogonal rows with entries in $\mu_3$, the third roots of unity,
and length $n$. Then
$$
 R=nI-B_0^*B_0
$$
has rank $k$, diagonal $k$ and $R^2=nR$. It is the Gram matrix of
a tight frame of $n$ vectors in dimension $k$. Since every third
root is one modulo $1-\omega$ in $\mathbb Z[\omega]$, where
$\omega=\exp(2\pi i/3)$, all entries of $R$ are congruent to $k$
modulo $1-\omega$. Thus for $3\nmid k$ no two vectors are orthogonal.
For such $k\ge2$ the connected theorem supplies a positive principal
minor of order $k$ at most $(k+1)^{k-1}$. Equality for the minimum
requires exactly the simplex lines described above with equal
multiplicities, in particular $k+1\mid n$. At $k=5$ this gives
the bound $6^4=1296$.

## 5. A uniform gap for additional lines

For the connected family in the theorem there is a dimension-free
form of rigidity. If the smallest positive Gram determinant is
greater than $0.97(k+1)^{k-1}$, the vectors occupy exactly $k+1$
lines. If moreover the original family is tight and all squared
inner-product moduli are integers, equality in (1) follows.
The complementary frames in Section 4 have this integrality.

To prove this, work with the normalized basis of Section 1 and
write $D=\det(B^*B)$. Suppose $D>0.97\,h(k)$. Then (5) forces
$r=1$ and $x>19/20$. Indeed for $r=2$ its right side is at most
$243/256$. For $r\ge3$ it is at most $4/(1+2/r)^r\le12/13$
by the first three terms of the binomial expansion. For $r=1$
use monotonicity in $x$.

Suppose some family vector $w=Bc$ has coefficient support $S$
of size $2\le s<k$. This time start the extension process from
that $S$. We have $\det G_S\le h(s)$ by the trace argument in
(2), using the Rayleigh quotient of $c_S$ and the bound
$\|c_S\|^2\ge s$. Subsequent extensions still satisfy (3) with
the original $x$. If this new process has $r'\ge2$ groups including
the initial one, the product estimate of Section 3 gives
$$
 \frac{D}{h(k)}
 \le \frac{h(2)^{r'}}{h(r'+1)}
       \left(1+\frac{1-x}{3}\right)^{r'-1}
 \le \frac{(3/4)(61/80)^{r'-1}}{h(r'+1)} .
$$
This bound decreases for $r'\ge2$ by log convexity of $h$ and
$(61/80)h(3)<h(4)$. At $r'=2$ it is already less than $0.97$.
Thus every family vector outside the basis lines has full
coefficient support.

If there are two different such lines, take unit representatives
$Bc,Bd$ from the family. At least $k-1$ of the two-row minors of
$[c,d]$ are nonzero. Indeed the ratios $d_i/c_i$ are not constant,
and a class of $a$ equal ratios contributes $a(k-a)\ge k-1$
pairs across its boundary. Each nonzero minor has modulus at
least one by exchanging the corresponding two basis vectors.
The frame operator after adjoining $Bc,Bd$ to the basis has trace
$k+2$ and determinant
$$
 D\det(I+cc^*+dd^*)
 =D\left(1+\|c\|^2+\|d\|^2+
            \sum_{i<j}|c_i d_j-c_j d_i|^2\right)\ge3kD .
$$
By the arithmetic-geometric mean inequality,
$$
 \frac{D}{h(k)}\le
 \frac{k+1}{3k}\left(\frac{k+2}{k+1}\right)^k<0.97 .
$$
For $k=2$ the expression is $8/9$. For $k\ge3$ put $t=k/(k+1)$
and bound it by $e^t/(3t)\le4e^{3/4}/9<0.97$. This contradiction
leaves exactly one extra line, since connectedness requires at
least one.

Finally suppose the original family is tight with integer squared
inner-product moduli. Choose representatives $v_i$ of the $k+1$
lines and let $m_i$ be their multiplicities. The matrix with
columns $\sqrt{m_i/n}\,v_i$ has orthonormal rows, so its Gram is
$I-zz^*$ for a unit vector $z$. Each $z_i$ is nonzero, since
otherwise the corresponding line would be orthogonal to all the
others. Put $b_i=n/m_i-k>0$. Comparing diagonal and off-diagonal
entries gives
$$
 \sum_i \frac1{k+b_i}=1,\qquad
 b_i b_j=|\langle v_i,v_j\rangle|^2\ge1\quad(i\ne j).
$$
If some $b_i=b<1$, all other $b_j$ are at least $1/b$, and
$$
 1\le\frac1{k+b}+\frac{k}{k+1/b}<1
$$
since $k>1$. Hence every $b_i=1$, by the sum identity.
The multiplicities coincide and after rephasing the representatives
their Gram is $(k+1)I-J$. This proves the asserted equality.
