# From 145 points to four independent quadratic equations on ten bits

We vary the identification of the cells in the
[order-145 construction](corner-examples.md). The point is to
make the factor five in the [divisibility test](corner.md)
determine the new rows almost completely.

**Theorem.** Under the hypotheses in Section 1, every single
extension of the 81 given blocks is encoded by a type
$a\in\{0,1,2,3\}$ and a word of length five over $\mathbb F_2^2$.
For each type the allowed words are cut out by linear equations
and at most one quadratic equation on ten bits. Different types
are automatically compatible. In the same type the words must
agree in exactly one position.

Completion is equivalent to finding **nine** compatible words
of each type. These four problems are independent. The proof
recovers sixteen words from nine. In particular the largest
extension of the starting array has size

$$
81+\sum_a m_a,\qquad m_a\in\{0,1,\ldots,8,16\},
$$

where $m_a$ is the maximum for type $a$. A
[worked construction](word-example.md) gives $(16,0,0,0)$.
Existence of data giving $(16,16,16,16)$ is open here.

## 1. Input in an orthogonal basis

There are four groups of five cells, each with four positions
$y\in\mathbb F_2^2$. In each cell use the orthonormal basis

$$
\tfrac12\mathbf1,\qquad \tfrac12 h_r,\quad
h_r(y)=(-1)^{r\cdot y},\quad 0\ne r\in\mathbb F_2^2.
$$

Let $E$ consist of the 20 constant columns and $F$ of the 60
other columns, extended by zero outside the respective cells.
Every index in the latter set has a group, a cell and a
nonconstant character. Write $P_0=I_4\otimes J_5$.

Take a matrix $H$ of order 20 and $W$ of order 60, both with
entries $0,\pm1$. Require

$$
HH^T=H^TH=9I-P_0,\qquad WW^T=W^TW=4I.
$$

* Each five by five block $H_{ab}$ has row and column sums
  $2[a=b]$. Each fifteen by fifteen block $W_{ab}$ is a signed
  permutation.
* For two cells $i,j$, the three by three submatrix in $W$
  has exactly $1-|H_{ij}|$ nonzero entries.

Use two skew-symmetric signed permutations $J_1,J_2$ of order 60.
In either permutation the three indices of each cell are matched
to indices from the three **other** groups, once each. Require

$$
WJ_1=J_2W,\qquad M_i=-I+2J_i.
\tag{1}
$$

Thus $M_iM_i^T=5I$ and $W M_1=M_2 W$.

For each group $b$, label its 15 nonconstant indices by all the
nonzero elements of $\mathbb F_2^4$, with labels summing to zero
on each triple. Make a block diagonal $64\times60$ matrix $\Lambda$
whose block $b$ has rows indexed by $x\in\mathbb F_2^4$ and
entries $(-1)^{x\cdot l}$ for the corresponding label $l$.
Let $Q=I_4\otimes J_{16,5}$, with $J_{16,5}$ all ones.
Define the sign matrices $C,D$ of the corner construction by

$$
C=Q E^T+\Lambda M_1 F^T,\qquad
D^T=4(E H E^T+F W F^T). \tag{2}
$$

To check the signs of $C$, in the row's own group a cell has
constant coefficient one and three other coefficients equal
to the negatives of three signs with product one. This reconstructs
a cell with one minus. In every other group the constant coefficient
vanishes and exactly one of the three other coefficients is
$\pm2$. This gives a balanced sign cell. The condition on each
cell pair gives the signs of $D$ immediately.

We have $Q^TQ=16P_0$, $Q^T\Lambda=0$ and
$\Lambda^T\Lambda=16I$. Hence

$$
C^TC=16E P_0 E^T+80FF^T,\qquad
DD^T=D^TD=144I-C^TC.
$$

The first matrix acts by 80 on a space of dimension $4+60=64$
and vanishes on its perpendicular, so $CC^T=80I$.
The row and column sums of $C$ are 10 and 8 respectively,
and $D$ has line sums 8. Thus the [corner theorem](corner.md)
gives 81 initial rows, with no further hypotheses.

## 2. The modulus five forces the word

In signs any new row is $[-1\mid u\mid z]$ of lengths $1,64,80$
by the corner theorem. The row $z$ has sum 10 and belongs to
the row space of $C$ by the eigenspace test there, since the two
Gram matrices of $D$ agree. Thus $zE$ is constant on each group.
Write its four values as $p_b$. The cell sums are $2p_b$, so
$\sum_b p_b=1$. Put $v=zF$. In a cell the possibilities are

| $p_b$ | The three entries of $v$ |
|---|---|
| $\pm2$ | All zero |
| $\pm1$ | All of absolute value one |
| $0$ | One entry $\pm2$, the others zero |

The other part of the row must be
$u=(20\mathbf1^T-z D^T C^T)/80$, by solving the intersections
$u C+z D^T=2\mathbf1^T$. Since $z D^T$ belongs to the row space
of $C$, this formula also suffices for those intersections. On
group $b$, (2) gives

$$
4u_b=(1-2p_b)\mathbf1^T-\tfrac15(v W M_1^T\Lambda^T)_b . \tag{3}
$$

Since $\Lambda^T\Lambda=16I$ and $W$ is invertible modulo five,
integrality implies $v M_2^T=0\bmod5$ by (1).
On an edge $(i,j)$ of $J_2$ with sign $(J_2)_{ij}=\epsilon$
this says

$$
v_j\equiv-2\epsilon v_i\pmod5 .
$$

There is a group $a$ with $p_a$ odd. In that group every
nonconstant coefficient is $\pm1$. Every cell in every other
group is matched to this group once, so has a coefficient of
absolute value two. By the table all the other $p_b$ vanish,
and consequently $p_a=1$. The entries of $v$ are now determined
by those in group $a$, including their signs.

Write $x_d\in\mathbb F_2^2$ for the negative position in cell
$d$ of group $a$. Define a row $f$ supported on the 15 indices
of that group by $f_{d,r}=h_r(x_d)$. We have shown that

$$
zE=\mathbf1_a^T,\qquad v=f M_2 ,
$$

where $\mathbf1_a$ indicates the five cells of group $a$.
Conversely any such word gives signs in $z$ by the cell table.
Moreover $v W M_1^T=5 f W$, so (3) reduces to

$$
4u_b=(1-2[a=b])\mathbf1^T-(f W\Lambda^T)_b. \tag{4}
$$

This gives the correct row sum 16 for $u$. It remains only to
test its signs.

## 3. Testing the signs on ten bits

For each $b$ make 16 signs $s_b(l)$ on $\mathbb F_2^4$. Use
$1-2[a=b]$ at zero and the entries of $-fW$ on the labels
of group $b$. All entries have absolute value one because
$W_{ab}$ is a signed permutation. Equation (4) is their Walsh
transform. Write $N_b$ for the labels carrying negative signs.

**Walsh test.** All the transformed values have absolute value
four if and only if

$$
\sum_{l\in N_b} l=0\quad\text{in }\mathbb F_2^4,\qquad
|N_b|\equiv2\pmod4. \tag{5}
$$

Indeed the coefficient at zero is $16-2|N_b|$. At $x\ne0$
the coefficient is $-2|N_b|+4\#\{l\in N_b:x\cdot l=1\}$.
Thus (5) says exactly that all coefficients are four modulo
eight. Each then has square at least 16, and Parseval gives a
total of 256, forcing equality.

Let $c$ consist of the 15 bits $r\cdot x_d$ for the word.
It is linear in the ten input bits. The indicator of $N_b$
is obtained from its value at the zero word by adding a
permutation of $c$, with a zero in coordinate zero. Thus the
first test is linear. For the second use

$$
\operatorname{wt}(a+c')=
\operatorname{wt}(a)+\operatorname{wt}(c')-2\,\#(\operatorname{supp}a\cap\operatorname{supp}c')
$$

for binary addition. The added vector has weight twice the
number of nonzero letters. Odd initial weight makes the test
impossible. Otherwise, after dividing by two and reducing modulo
two, all four tests have the same quadratic term, up to linear
and constant terms. It is

$$
Q_0(x)=\sum_{d=0}^4(x_{d,1}+x_{d,2}+x_{d,1}x_{d,2}),
$$

the parity of the number of nonzero letters. Subtract one test
from the other three to obtain the stated linear equations and
one quadratic.

## 4. Compatibility and recovery from nine words

For two new rows, (4) and orthogonality of the four rows of
$J_4-2I_4$ give

$$
uu'^T=4[a=a']+4 f f'^T,\qquad
zz'^T=5[a=a']+5 f f'^T.
$$

For different types both vanish. For the same type $f f'^T=4j-5$,
where $j$ counts equal letters. Thus the whole sign rows have
inner product one precisely when $j=1$. Projection to any two
letter positions is injective on a compatible family, so its
size is at most 16. A full array needs 16 of each type.

Translate any compatible family of one type by one of its words
and let $U$ be its binary linear span. Differences of distinct
words have weight four in letters, so $Q_0$ vanishes on the
generators and their pairwise sums. By polarization it vanishes
on $U$. This forces $\dim U\le4$. Indeed the polar form is
nonsingular, so the dimension is at most five. In dimension five
we would have $U^\perp=U$. Summing $(-1)^{Q_0}$ on cosets of $U$
would give 32, since the sum vanishes on all other cosets.
But the sum over all words is $(1-3)^5=-32$.

Nine words force dimension four. As nine is more than half of 16,
every element of $U$ occurs as a difference by intersecting two
translates. Every nonzero element therefore has weight four.
On the affine span the tests in Section 3 are all affine linear
since $Q_0$ vanishes on the direction space. They hold throughout.
This recovers 16 compatible words. In particular one can seek a
four-dimensional binary subspace projecting bijectively onto any
two letters, then impose the tests on an affine translate.
