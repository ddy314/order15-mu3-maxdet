# A 145-point partial design with room for exactly three more blocks

We work at $(v,k,\lambda)=(145,64,28)$. All rows below are
sign rows, with the negative positions giving a block. Thus we
want sum 17 and inner product one between different rows.

**Theorem.** There are 117 blocks on 145 points with the required
intersections such that the largest extension has 120 blocks.
The 117 blocks pass the [local integrality test](local.md), as
do the first 118 and 119 blocks of the explicit extension below.
Even after adding all three blocks, no two points occur together
more than 27 times.

The obstruction comes from a fixed pattern on 36 positions
of every possible new row. It concerns this initial array only.
The starting 81 blocks will be one of the
[two orthogonal families](last-column.md).

## 1. The tensor square and 36 further blocks

Use the affine plane on nine points. Index a $9\times12$ matrix
$A$ by $p=(x,y)\in\mathbb F_3^2$ and $(i,u)$ with
$i\in\{0,1,2,3\}$ and $u\in\mathbb F_3$. Set

$$
A_{p,iu}=1-2[\ell_i(p)=u],\qquad
(\ell_0,\ell_1,\ell_2,\ell_3)=(x,y,x+y,x-y).
$$

Here brackets denote indicators. Each triple sums to one in a row,
each column sums to three and $AA^T=12I$ since different points
agree in exactly one parallel class. Put $X=A\otimes A$ with
positions $(i,u,j,v)$. Its 81 rows have sum 16, its columns sum
to nine and $XX^T=144I$. Use the rows $[1\mid X]$.

Take

$$
C=\begin{pmatrix}
0&1&1&1\\
-1&0&1&-1\\
-1&-1&0&1\\
-1&1&-1&0
\end{pmatrix},\quad
K=\begin{pmatrix}1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1\end{pmatrix},\quad
D=\begin{pmatrix}1&-1&1&1\\1&1&-1&1\\1&1&1&-1\end{pmatrix}.
$$

Let $S=I_4\otimes D$, $T=C\otimes K$, of size $12\times16$
with columns indexed by $(i,j)$. For each row $r$ and each
$l\in\mathbb F_3$ put

$$
Y_{rl}(i,u,j,v)=S_{r,ij}+T_{r,ij}(1-2[u=l]).
$$

The supports are complementary. For $r=(i',k)$ the sum over $j$
is $2[i=i']$ independently of $u,v$. Consequently $Y$ has row
sums 18 and $XY^T=2J$, using the two triple sums in $A$.

We have $SS^T=4I$, $TT^T=12I$, $ST^T+TS^T=0$ since $C$ is
skew-symmetric and $DK^T$ symmetric. For fixed $l,l'$ the Gram
block is

$$
9SS^T+3(ST^T+TS^T)+3(4[l=l']-1)TT^T=144[l=l']I .
$$

Hence the 36 rows $[-1\mid Y]$ bring the total to 117.

## 2. Every additional block agrees on 36 positions

Consider any new sign row $[c\mid z^T]$. If $c=1$, then $Xz=0$,
impossible since the columns of $X$ sum to nine and $z$ would
sum to 16. Thus $c=-1$ and

$$
\mathbf1^Tz=18,\qquad Xz=2\mathbf1,\qquad Yz=0. \tag{1}
$$

First we show that $z$ is independent of $u$. Decompose
$\mathbb R^{12}$ orthogonally as

$$
\mathbb R\mathbf1\ \perp\ U\ \perp\ W ,
$$

where $U$ consists of vectors of sum zero in each triple and
$W$ of vectors constant on each triple with total sum zero.
The row space of $A$ equals $\mathbb R\mathbf1\oplus U$
by the triple sums and rank nine. Thus $Xz=2\mathbf1$ makes $z$
perpendicular to $U\otimes(\mathbb R\mathbf1\oplus U)$,
by subtracting $\mathbf1/8$ from $z$ to get a vector in the
kernel of $X$.

Differences of rows of $Y$ with $r$ fixed and $l$ varying span,
as $r$ varies, $U\otimes W$. Indeed the three sign triples
$1-2[u=l]$ have differences spanning the zero-sum plane,
$C$ is invertible and the rows of $K$ span the zero-sum space
on four positions. So $z$ is perpendicular to
$U\otimes\mathbb R^{12}$ as claimed.

Write $z_{ijv}$ for the remaining signs and put $t_{ij}=\sum_v z_{ijv}$.
Then

$$
t_{ij}\in\{-3,-1,1,3\},\qquad
\sum_{ij}t_{ij}=6,\qquad \sum_i t_{ij}\equiv0\pmod3 . \tag{2}
$$

For the congruence, the vector $(\sum_i z_{ijv})_{j,v}$ is
perpendicular to $U$ by (1) applied to $\mathbf1\otimes U$,
so its values are independent of $v$ within each triple.

Sum the three equations in $Yz=0$ for each $r$. They give
$Lt=0$ for $L=3S+T$, viewing $t$ as a vector on the 16 cells.
Subtracting the equations for indices $k,k'\in\{1,2,3\}$
within each block row gives

$$
(2C-6I)(t_{\cdot k}-t_{\cdot k'})=0 .
$$

Since $C$ is skew-symmetric this forces the last three columns
of $t$ to agree. Write $t=(a,b,b,b)$ in column notation.
The system now reads

$$
3(a+b)+C(a-b)=0 .
$$

Write $a'=a_1+a_2+a_3$ and similarly $b'$. The first equation,
the sum of the last three, and (2) give

$$
3(a_0+b_0)+a'-b'=0,\quad
a'+b'=a_0-b_0,\quad a_0+3b_0+a'+3b'=6 .
$$

In particular $b_0+b'=3-a_0$ and $3a_0+2b_0=3$.
By (2) the first identity gives $3\mid a_0$. The second then
forces $a_0=3$, $b_0=-3$. Thus on $i=0$ every $z$ has the
common pattern $(1,-1,-1,-1)$ in $j$, repeated over $u,v$.

These 36 positions sum to $-18$, leaving sum 36 on the other
108 positions. Let $f$ equal the common pattern on the first 36
and $1/3$ everywhere else. Each possible $z$ satisfies

$$
f^T z=48=\|f\|^2.
$$

The tails of distinct new rows are orthogonal of squared length
144. Bessel's inequality applied to $f$ bounds their number by
$144/48=3$.

## 3. Attaining the upper bound

Put $p=(1,-1,-1,-1)$ and $e=(1,1,1,1)$. Use the three arrays
on the 16 cells with first row $p$ and remaining rows a cyclic
permutation of $(e,-p,p)$. Let $Z$ have these three flattened
rows. They have sums two and $ZZ^T=16I$. Also $LZ^T=0$ by
$3(a+b)+C(a-b)=0$ above, first for $(p,e,-p,p)$ and then by
cyclic symmetry of $C$ on the last three indices.

Repeat each cell at every $u,v$ to obtain three sign rows of
length 144. They now have sums 18, are orthogonal to each other
and to $Y$ by $LZ^T=0$, and pair to two with $X$ by the triple
sums. Prepend $-1$ to each. This attains 120.

For the local test, consider a position with $i>0,j>0$. Its
column sum after 117 rows is $9+2=11$ since $L$ has column
sum two there. It occurs 53 times, with deficit 11 coprime to
$145-117=28$. After adding the first one or two rows of $Z$
there is still such a position with deficit 11, by choosing $i$
so that these rows are positive there. The remaining counts
27 and 26 are also coprime to 11. The [local criterion](local.md)
proves the assertions.

## 4. No overused point pairs

Here are details for checking the pair bound without listing
the 120 blocks. On the cells put $w_{ij}=1-2[i>0,\ j=0]$.
We have $LL^T=48I$, $Lw=Zw=0$. These follow from Section 1
and the displayed matrices. The rows of $L$ and $Z$ therefore
give an orthogonal basis of $w^\perp$ and

$$
L^TL/3+Z^TZ=16I-ww^T .
$$

The first sign column of the 120 rows has sum 42. Any other
column $c=(i,u,j,v)$ has sum $s_c=9+(L^T\mathbf1+Z^T\mathbf1)_{ij}$,
equal to 12 if $w_{ij}=1$ and 22 otherwise. Its inner product
with the first is $18-s_c$.

For two other columns $c,c'$ write $\delta_i=[i=i']$ and
similarly for $u,j,v$. The column inner product in $A$ is
$\alpha=1+4\delta_i(3\delta_u-1)$ on the first factor and
$\beta=1+4\delta_j(3\delta_v-1)$ on the second. In $Y$ subtract
the mean over $l$ before taking products. The mean part contributes
$L^TL/3$ on the cells and the remaining part contributes
$(4\delta_u-4/3)T^TT$ entrywise. Since
$(T^TT)_{ij,i'j'}=3\delta_i(4\delta_j-1)$, the total product is

$$
\begin{aligned}
h_c^Th_{c'}&=\alpha\beta+16\delta_i\delta_j-w_{ij}w_{i'j'}
             +(\alpha-1)(4\delta_j-1)\\
&=12\alpha\delta_j\delta_v+1+(16\delta_i-4)\delta_j-w_{ij}w_{i'j'} .
\end{aligned}
$$

For distinct columns this is at most 12. Indeed for $j=j'$ and
$i=i'$ the last two signs $w$ agree, and $v=v'$ would force
$\alpha=-3$. For $j=j'$ and $i\ne i'$ one has $\alpha=1$.
For $j\ne j'$ the bound is two. Thus the incidence count for
any distinct pair is at most $(120-12-12+12)/4=27$.

After all three additions the point deficits are 25, 10 and 15.
They have a common factor five with the number of missing blocks,
and $5\nmid36$. At this stage even the local test fails. The
argument in Section 2 bounds extensions already at 117, while
the local test still passes.
