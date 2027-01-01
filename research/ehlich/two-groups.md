# Two full groups at 511

We construct **146 binary columns** for the table $Q$ of
[the first group](starter.md). They have weight 247. Two columns
in the same group meet in 120 positions and columns in different
groups meet in 119. The two projected groups span a totally
isotropic space of dimension **144** over $\mathbb F_{127}$.
Its orthogonal quotient has dimension **216**.

The construction splits into a linear equation and a coloring.
The linear equation enforces *all* intersections with the first
group. Its solution fixes how many of three identical blocks to
use at each position. The colors decide which ones and control
only the new within-group intersections.

## 1. Turning the remaining choices into colors

Use $\mathbb F_{73}$ for the positions in each block. For a word
$f$ let $L_f$ have entry $f(x-t)$ in row $x$, column $t$. Thus
$L_f g=f*g$ is cyclic convolution. Denote the seven circulants
of group zero by $A_i$ as in the first note, with
$A_1=A_2=A_4=R$. We construct group one with circulants
$B_i=L_{b_i}$.

First prescribe just $b_i$ for $i\in F=\{0,3,5,6\}$. The required
sum of the other blocks is

$$
y=R^{-1}\left(119\mathbf1-\sum_{i\in F} A_i^T b_i\right),
\qquad R^{-1}=(2R+2I-J)/36. \tag{1}
$$

For $y(x)\in\{0,1,2,3\}$ put $p(x)={\bf1}_{y(x)\ge2}$ and
$d(x)=y(x)-3p(x)$. At the positions with $d(x)\ne0$ choose
colors $c(x)\in\{1,2,4\}$ and set

$$
b_i(x)=p(x)+d(x){\bf1}_{c(x)=i},\qquad i=1,2,4. \tag{2}
$$

This is exactly the set of binary splittings. At height one the
color specifies the selected block. At height two it specifies the
omitted block. The sum of the three contributions to the intersection
at shift $h$ is

$$
\sum_x \big(3p_xp_{x+h}+p_xd_{x+h}+d_xp_{x+h}\big)
 +\sum_x d_x d_{x+h}{\bf1}_{c(x)=c(x+h)}. \tag{3}
$$

In the last sum the unused colors do not matter. Once the heights
are fixed the entire dependence on the coloring is a signed count
of equal colors.

## 2. Explicit words and verification

Use $V=\langle8\rangle=\{1,8,64\}$ as in the first note.
Each string gives values on $5^aV$ for $a=0,\ldots,23$, then
the value at zero after a space. A dash is an unused color.

~~~
b0   000010011000100111010011 1
b3   011100001110000110011011 0
b5   111000110001001101011100 0
b6   100001010110001011000110 1
y    222121111123121132112112 2
c    24444421214-2214-2111211 2
~~~

The seven block sizes from (2), in row order $0,\ldots,6$, are
$31,46,36,36,31,36,31$ as required by $Q_{\cdot1}$.

All seven blocks of either group are constant on the displayed
orbits. For (1) the next two lines give respectively
$\sum_{i\in F}A_i^T b_i$ and $Ry$. The order of positions is the
same as for the words.

~~~
65 63 64 64 58 64 67 69 62 62 64 61 64 60 62 64 59 64 63 64 69 62 60 65   62
54 56 55 55 61 55 52 50 57 57 55 58 55 59 57 55 60 55 56 55 50 57 59 54   57
~~~

Each pair sums to 119. This checks all intersections with the
first group by translation. For the new autocorrelation,
negation also preserves the counts. Use $h=5^a$ for
$a=0,\ldots,11$, since $-1=5^{36}$. The lines are the contribution
from $F$, the first sum of (3), and the equal-color sum of (3).

~~~
58 66 58 59 59 61 67 60 66 63 58 55
60 58 58 58 56 56 56 59 61 55 60 58
 2 -4  4  3  5  3 -3  1 -7  2  2  7
~~~

Each column sums to 120. All entries of these short checks are
obtained by addition in $\mathbb F_{73}$. For example, for two
orbit words $f,g$ the count at $h$ is

$$
f(0)g(h)+\sum_{a=0}^{23} f(5^a)
  \sum_{v\in\{1,8,64\}} g(5^av+h).
$$

Applying this to the first group against the second gives the
first check, and applying it to each new block against itself
gives the second. The [first group's own check](starter.md)
uses just four shifts. This proves the claimed Gram identities.

## 3. Why the projected dimensions add

There is a useful invertibility property of short integer words.
Write $W=\mathbf1^\perp\subset\mathbb F_{127}^{73}$.

**Lemma.** If $f$ is any nonconstant word of length 73 with
entries $0,1,-1$, then $L_f$ is invertible on $W$.

**Proof.** On the integral zero-sum lattice the determinant is
the product of the Fourier coefficients at the 72 nontrivial
characters. None vanishes since the cyclotomic polynomial of 73
is irreducible over the rationals and $f$ is nonconstant. Parseval
and the arithmetic-geometric mean give

$$
0<|\det|\le (73^2/72)^{36}<127^{36}.
$$

But $127^{18}=-1$ and $127^{12}=8$ modulo 73, so the order of
127 is 36. In characteristic 127 a zero at any nontrivial
73rd root would give a kernel of dimension at least 36 by
Frobenius. Then $127^{36}$ would divide the integral determinant,
by Smith normal form. This is impossible. $\square$

Stack the blocks vertically to give $A,B$. Their projected column
space is $S=AW+BW$ in $W^7$, since subtracting each block mean
is the same as restricting both circulants to zero sums.
In blocks 1 and 2 the map $(u,v)\mapsto Au+Bv$ reads

$$
(Ru+B_1v,\ Ru+B_2v).
$$

Here $B_1-B_2$ is invertible on $W$ by the lemma since its word
has sum ten. The map to these two blocks is an isomorphism.
Thus $\dim S=144$, independently of the detailed choice of the
second group with these sizes. The Gram equations make $S$
totally isotropic.

## 4. Continuing without translation symmetry

The maximal isotropic spaces containing $S$ correspond to the
108-dimensional totally isotropic spaces of the split quotient
$S^\perp/S$ of dimension $504-288=216$. For explicit coordinates,
take $x\in S^\perp$ and subtract $Au+Bv$, with

$$
v=(B_1-B_2)^{-1}(x_1-x_2),\qquad u=R^{-1}(x_1-B_1v).
$$

This gives the unique representative vanishing on blocks 1 and 2.
The other five blocks satisfy $A^T x=B^T x=0$ for the new
representative. Their ordinary dot product is the quotient form.

For an additional column one may prescribe the other five binary
blocks first. Subtract their contributions to the intersections
from $119\mathbf1$ for each of $A,B$, giving vectors $a,b$.
The last two blocks $x_1,x_2$ are forced over the rationals by

$$
s=R^{-1}a,\qquad
x_1=(B_1^T-B_2^T)^{-1}(b-B_2^T s),\qquad x_2=s-x_1.
$$

The inverse on constants exists since the difference of the two
block sizes is ten. Keep only binary columns of the required type
whose projections represent classes in the chosen space. Any
**358** such distinct columns suffice by the
[completion theorem](completion.md), since $146+358=504$.
This step imposes no translation rule on the other five types.
Every choice of space passes the [local rank test](marked.md),
since the five remaining deficits are $H Q e_j$ with
$Q^TQ\equiv200I\bmod73$.

### None of the other types is already in the span

Let $x$ be binary of any remaining type $j$ and write $\pi x$
for its projection subtracting the seven block means. If
$\pi x\in S$, the three equal blocks of $A$ imply that

$$
g=(x_1-x_2)*(b_1-b_4)-(x_1-x_4)*(b_1-b_2)
$$

is constant modulo 127. Indeed the projected differences are
convolutions with the same coefficient word $v$, and convolution
commutes. Each integer coefficient of $g$ is a sum of 73 terms
of absolute value at most one. Each term is, up to sign, a
three-by-three determinant with one row of ones and two binary
rows, so this bound follows by subtracting the first column
from the other two.

The sum of the coefficients is
$15(Q_{1j}-Q_{2j})-10(Q_{1j}-Q_{4j})$. For $j=2,3,4,5,6$
the sums and the residues after division by 73 are

$$
(-175,50,175,-75,25),\qquad (15,32,-15,-48,16).
$$

Each residue has just one representative in $[-73,73]$.
Thus $g$ would be constant as an integer word, but none of
the five sums is divisible by 73.

In particular a further compatible column requires a nonzero
class in the quotient. The block-sum equations and
the two sets of intersections leave an affine space of dimension
360 over the reals. Indeed for each fixed type there are seven
independent block sums and two independent sets of 72 equations
on the zero-sum space by Section 3. Projection on suitable
coordinates bounds its binary points by $2^{360}$. By the
[isotropic line count](starter.md), a uniform choice in the
quotient therefore admits any further binary column with
probability at most

$$
\frac{5\cdot2^{360}}{127^{107}+1}<2^{-385}.
$$

For the inequality, $(127/128)^{107}>(127/128)^{112}>5/16$
by Bernoulli's inequality on four factors of exponent 28.
The construction does not establish completion to 511 columns.
