# Two inputs from affine planes and four short words

We construct the first and last block rows of the
[corner theorem](corner.md) for $q=6,8$. This gives all 49 or
81 blocks avoiding a specified point. At both orders the proof
also prescribes a short alphabet for the remaining blocks.
At order 85 we give a reason to change the input before trying
to complete it. We finish with a full example at order 13.

Write $q=2t$, $s=t+1$, $k=4t^2$, $m=4ts$.
We use signs $C=J-2P$ and $D=J-2Z$, so the given rows are

$$
\begin{pmatrix}
1&-\mathbf1^T&\mathbf1^T\\
\mathbf1&C^T&D
\end{pmatrix}.
$$

Label the $m$ positions by $(a,d,y)$ in four groups $a$, each
with $s$ cells $d$ of size $t$, indexed within by $y\in\mathbb F_t$.
Let

$$
K=I_{4s}\otimes J_t,\qquad L=I_4\otimes J_{st}.
$$

The rectangular ingredient has row sums $q+2$ and column sums
$q$. The square one has line sums $q$. We will verify

$$
\begin{aligned}
CC^T&=mI,& C^TC&=mI-4sK+4L,\\
DD^T&=D^TD=q^2 I+4sK-4L .
\end{aligned} \tag{1}
$$

These identities give (2) of the corner theorem on converting back
to incidence matrices.

## 1. The plane

The idea of using an affine plane for a rectangular design is
related to [Beker and Mitchell's construction](https://doi.org/10.1016/0378-3758(78)90013-7).
Here are all the matrices needed. Put $G_j=J_j-2I_j$.
Start with a sign matrix $F$ of order $4t$, written in four by
four blocks, with

$$
FF^T=F^TF=4sI-4I_4\otimes J_t.
$$

Require constant row and column sum within block $(a,b)$,
denoted by $M_{ab}$, with $MM^T=4I$ and line sums two.

* For $t=3$ take $F=G_4\otimes G_3$, $M=G_4$.
* For $t=4$ label the four groups by the two-bit vectors.
  Write $h_i(y)=(-1)^{i\cdot y}$ for the four sign columns
  indexed by $y$, identifying $\mathbb F_4$ additively with
  the two-bit vectors. Use $F_{aa}=G_4$ and
  $F_{ab}=h_{a+b}h_{a+b}^T=-F_{ba}$ for $a<b$ in a fixed
  order. Here $M=2I$. To check the Gram, the off-diagonal part
  is skew and commutes with the diagonal part. Its product with
  its transpose is block diagonal, since distinct nonconstant
  characters are orthogonal. Each diagonal block is
  $4\sum_{i\ne0}h_i h_i^T=16I-4J$. Adding $G_4^2=4I$
  gives the result.

For $x\in\mathbb F_t^2$ use the $s$ forms
$x_1$ and $x_2+c x_1$ for $c\in\mathbb F_t$, in any order
$\ell_d$. Define

$$
C_{(a,x),(b,d,y)}=(F_{ab})_{\ell_d(x),y}.
$$

The line sums follow by summing within blocks and using the
$t$ occurrences of each value of a form. For two columns in the
same direction $d$, the Gram entries are those of $tF^TF$.
Between distinct directions all ordered pairs of values occur
once, giving entries of $M^TM$ repeated on whole cells. Thus
$C^TC=mI-4sK+4L$. Its kernel consists of vectors constant on
each cell with zero sum on each of the four groups. On the
perpendicular space, of dimension $m-4(s-1)=k$, it acts by
$m$. Hence $CC^T=mI$.

## 2. Four words give the square corner

Use the abelian group $H$ of order $st$ on $(d,y)$, with
$\mathbb F_t$ additive in the second coordinate. For each of
four words $f_j$ let its matrix have entries $f_j(v-u)$ at
$u,v\in H$. Call these matrices $A,B,E,F_0$ in order.
Let $R_0$ be inversion on $H$, or the identity when the four
matrices are symmetric. Set

$$
D=\begin{pmatrix}
 A&B R_0&E R_0&F_0 R_0\\
 -B R_0&A&-F_0^T R_0&E^T R_0\\
 -E R_0&F_0^T R_0&A&-B^T R_0\\
 -F_0 R_0&-E^T R_0&B^T R_0&A
\end{pmatrix}. \tag{2}
$$

This is the Goethals–Seidel array. Indeed the four matrices
and their transposes commute and $R_0 X R_0=X^T$ for each.
Multiplication cancels the off-diagonal Gram blocks on either
side, with diagonal blocks $\sum_X XX^T$.
The word sums will be $q,0,0,0$.

On each character of $H$ the last sum acts by the sum of the
four squared absolute Fourier coefficients. For (1) we need
$q^2$ at the trivial character and at every character nontrivial
on the $y$ coordinate. At the remaining characters we need
$q^2+m=v-1$.

### Order 85

Use $d\in\mathbb F_2^2$ in binary order and $R_0=I$.
Specify the four words by their sums over $y$.

$$
\begin{pmatrix}
3&1&1&1\\
3&1&-3&-1\\
3&-3&-1&1\\
3&-1&1&-3
\end{pmatrix}. \tag{3}
$$

An entry $\pm3$ means a constant triple of that sign. An entry
$\pm1$ means $\pm(1-2[y=0])$. These are symmetric words.
For the trivial $y$ character the constant coefficient vector
is $(6,0,0,0)$. At each nonconstant character on the four cells
the absolute values are $2,0,4,8$ in some order, of total
squared modulus 84.

For either nontrivial $y$ character replace the entries $\pm3$
by zero and the entries $\pm1$ by $\mp2$. The constant
coefficient vector then has only its first entry nonzero, of
modulus six. At each of the other three cell characters the
absolute values are $2,0,4,4$, of total squared modulus 36.
This proves (1).

### Order 145

Use $d\in\mathbb Z/5$ and inversion for $R_0$.
With $h_0=\mathbf1$ and $h_1,h_2,h_3$ the three nontrivial
characters from Section 1, the entries of the following table
are whole cells.

$$
\begin{pmatrix}
 h_0& h_0&h_1&h_2&h_3\\
 h_0&-h_0&h_1&h_2&h_3\\
 h_0&-h_0&h_1&h_2&h_3\\
 h_0& h_1&-h_0&h_2&h_3
\end{pmatrix}. \tag{4}
$$

Each nontrivial $y$ character gives a single coefficient four
in each row after the transform on $y$. Every frequency on
the five cells then has total energy 64.

For the trivial $y$ character divide by four before transforming
on the cells. The four rows are supported on pairs, the first
with equal signs at distance one, the next two with opposite
signs at distance one and the last with opposite signs at distance
two. Their summed periodic autocorrelation is eight at zero and
minus one at every nonzero shift. Its transform is four at zero
and nine elsewhere. Restoring the factor $4^2$ gives the desired
64 and 144.

## 3. The alphabet of every completion

Write $T=J-2R$ for the remaining rectangle in the corner theorem.
By (1) and the column Gram it must satisfy $T^TT=C^TC$.
Its rows lie in the row space of $C$. Thus in a row of $T$,
all $s$ cells of group $a$ have a common sum $r_a$.
We have $\sum_a r_a=2$ by the row sum $q+2$.
For each group the sum of $r_a^2$ over all $k$ rows is $k$.
Indeed for a single cell indicator $b$ that sum is
$\|T b\|^2=\|C b\|^2=mt-4st^2+4t^2=4t^2$.

For $t=3$ each $r_a$ is odd. For $t=4$ each is even and their sum
is two. In either case $\sum_a r_a^2\ge4$ in each row, so equality
is forced throughout. This gives the following description.

* At 85 one group has sum $-1$ on each triple and the other
  three have sum $1$. A row is specified by this group and
  **16 trits** giving the exceptional positions in the triples.
* At 145 one group has sum two on each cell and the others
  sum zero. A row is specified by this group, five choices of
  one negative position out of four, and fifteen balanced
  four-entry sign patterns.

In either case each distinguished group occurs on $t^2$ rows
by the column sums. Translating these rows to binary gives
the inputs to (6) and (8) of the [corner theorem](corner.md).
At 145 it suffices to find 57 distinct such rows satisfying those
tests for a common translate. We use (4) as an ingredient in a
[different pairing of the cells](words.md), which reduces the
conditions to four independent problems on words of length five.

## 4. Why the first example needs to change

In fact the 49 rows at 85 as printed admit **no** further block.
For any single further block with sign tail $z$ of length 48,
the eigenspace condition in (6) of the corner theorem puts $z$
in the row space of $C$. Its cell sums $r_a$ thus exist and
sum to two even before the full-basis argument. Its other 36 signs
would be

$$
(16\mathbf1-C D^T z)/48 ,
$$

by the cross intersections and $CC^T=48I$. In particular
$C D^T z\equiv\mathbf1\bmod3$.

Evaluate at the origin of each of the four affine planes in
Section 1. In (3) summing the first matrix over the cell direction
gives $J_3+3G_3\equiv J_3\bmod3$, and the last three matrices
give zero. Since the row of $G_3$ at zero sums to one,
the four entries of $CD^Tz$ at these origins are congruent to
$4G_4 r$ modulo three. Therefore $G_4 r\equiv\mathbf1\bmod3$.
Together with $\sum r_a=2$ this gives $r_a\equiv-1\bmod3$ for
each $a$. Of the four possible sums $-3,-1,1,3$ only $-1$ works,
contradicting the total. The obstruction uses how the cells of
the two ingredients are identified.

## 5. A case where the corner is integral

At $q=2$, take $C=T=G_4\otimes\mathbf1_2^T$ and

$$
D=I_4\otimes J_2+S\otimes(2I_2-J_2),\qquad
S=\begin{pmatrix}
0&1&1&1\\
-1&0&1&-1\\
-1&-1&0&1\\
-1&1&-1&0
\end{pmatrix}.
$$

Here $SS^T=3I$. Thus $CC^T=8I$ and
$DD^T=D^TD=12I-C^TC$, with the required line sums.
Since $J_2(2I_2-J_2)=0$, the missing sign corner is
$(8J-CD^TC^T)/8=G_4$. This gives all 13 blocks. The examples
at 85 and 145 give the two rectangular and square ingredients,
without claiming an integral missing corner at either order.
