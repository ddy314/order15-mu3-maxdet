# The three missing columns at every order

Let $P$ have $n$ rows and $n-3$ orthogonal columns with entries in
$\mu_6$. Keep all of $P$ fixed. Count completions up to permutation
and sixth-root scaling of the three new columns. Write

$$
z=e^{\pi i/3},\quad \omega=z^2,\quad E=\mathbb Z[z],\quad
\delta=1-\omega,\quad N(a)=a\bar a,\quad D=nI-PP^*.
$$

Write $D_3,D_2,D_7$ for the reductions of $D$ modulo $\delta,2,3-z$
respectively, over $\mathbb F_3,\mathbb F_4,\mathbb F_7$. They send
$z$ to $-1$, a root of $X^2+X+1$, and $3$ respectively.

**Theorem.** The possible counts are exactly $0,1,2,3,7,12$. The
following rule reads the answer from $n$ and $D$ alone.

1. If $n$ is odd and is not a norm in $E$, the count is zero.
2. If $D_3$ has both a zero row and a nonzero row, the count is zero.
3. If $D_3=0$, join two distinct indices when $N(D_{ij})$ is 0 or 9.
   The number $c$ of connected components is at most four.

   | $c$ | 1 | 2 | 3 | 4 |
   |---:|---:|---:|---:|---:|
   | Completions | 12 | 2 | 1 | 0 |

4. Otherwise $D_3$ has no zero row. Use the following table in order.

   | Test | Completions |
   |---|---:|
   | $\operatorname{rank}D_2=1$ and every $N(D_{ij})$ is 1 or 9 | 7 |
   | $\operatorname{rank}D_2=1$ in all other cases | 3 |
   | $\operatorname{rank}D_7<3$ | 2 |
   | All other cases | 1 |

The proof also gives all the completions from one integral factor of
$D$. In particular the four components in the first table correspond
to four mutually unbiased bases in dimension three. The second table
comes from changing the phases in a pair of columns or applying a
single explicit rational unitary matrix of denominator $3-z$ or its
conjugate. [Examples](triple-examples.md) realize every count.

## 1. What an integral factor looks like

By the [determinant condition and small-rank lemma](completion.md),
after step 1 there exists $W\in E^{n\times3}$ with

$$
WW^*=D,\qquad W^*W=nI_3 .
$$

Every row has squared length three. It is either flat (three units)
or a multiple by a unit of $\tau e_j^T$, where $\tau=2z-1$ has norm
three. Call the latter an axis row. A factor with all rows flat is
precisely a completion, since $PP^*+WW^*=nI$. All other factors of
the same size are $WU$ for a unitary matrix $U$, by equality of the
row Gram matrices.

An axis row gives a zero row in $D_3$. In a flat factor every
row reduces to a sign triple. Two such triples have zero dot
product over $\mathbb F_3$ exactly when they agree up to sign.
Thus even one zero row of $D_3$ forces $D_3=0$ for a completion.
This proves step 2. When $D_3$ has no zero row **every** integral
factor is flat.

## 2. Four bases when $D_3=0$

Here $3\mid n$ since $(W^*W)^2=W^*DW$. After sign changes of
the three columns and multiplication of individual rows by units,
the row directions belong to the following four bases. Row scalings
in this description are undone after the change of basis.

* The three coordinate axes, with representatives $\tau e_j^T$.
* For each $s\in\mathbb F_3$ the three directions
  $(1,\omega^a,\omega^{s-a})$, $a\in\mathbb F_3$.

Indeed all flat rows agree up to sign modulo $\delta$. The inner
product of two different directions within one basis vanishes.
Between bases its squared modulus is three. This follows from
$1+\omega+\omega^2=0$. Hence the graph in step 3 determines exactly
the occupied bases, including any repetitions of a direction.

Each occupied basis occurs with equal multiplicities on its three
directions. To see this, take a row representative $u$ of that basis
and expand $uW^*Wu^*=3n$ as a sum of squared inner products.
An occurrence of its own direction contributes nine, the two other
directions contribute zero, and all other bases contribute three
per row. Comparing the three choices of $u$ proves the assertion.

We may always arrange that the axes are occupied. If necessary
start from a flat basis. Apply a diagonal matrix of cubic phases
to make the product of its three entries one on each normalized
row. Right multiplication by $F/\tau$, with
$F=(\omega^{ij})_{0\le i,j<3}$, takes this basis to axes and
the other two flat bases to flat rows. In fact the three sums
in a row times $F$ are divisible by $\delta$, and for a cubic
triple of product different from one each has norm three. For
product one they are a unit times a permutation of $(3,0,0)$.
The factor $\tau$ differs from $\delta$ by a unit.

With axes occupied, a change $U$ to a flat factor must have
$\tau U$ a matrix of sixth roots. Up to right monomial operations,

$$
U=\operatorname{diag}(\alpha_0,\alpha_1,\alpha_2)F/\tau,\qquad
\alpha_j\in\mu_6 .
$$

Indeed after making the first row constant, a zero-sum triple
of units is a unit times a permutation of $(1,\omega,\omega^2)$.
Order the columns using the second row. Orthogonality then fixes
the third row up to a scalar. Two diagonal choices are equivalent
exactly up to a common unit and a factor $(1,\omega^j,\omega^{2j})$
from cyclically shifting the columns. This follows by comparing
the first two rows. With only axes present the count is
$6^3/(6\cdot3)=12$.

If another basis is occupied the $\alpha_j$ must all agree
modulo $\delta$, since the numerator of every new entry must be
divisible by $\tau$ and three signs sum to zero modulo three
only when all agree. Up to a common unit take them cubic.
There are now three choices, distinguished by
$\alpha_0\alpha_1\alpha_2$. Each occupied flat basis forbids
exactly the product $\omega^{-s}$ by the Fourier calculation.
This gives $3-(c-1)=4-c$ and proves step 3.

## 3. A pair of columns equal up to signs

From now on $D_3$ has no zero row and $W$ is flat. We first
describe exactly the case $\operatorname{rank}D_2=1$.

It occurs if and only if some two columns of $W$ are proportional
modulo 2. In one direction, after scaling by units, those columns
agree up to signs over $E$. They cancel in $WW^*$ modulo 2,
leaving the third column. In the other direction, reduce $W$
modulo 2. Rank one is immediate and rank three would give
$\operatorname{rank}D_2=3$. In rank two the one-dimensional
kernel must meet the image of $W^*$ nontrivially because
$\operatorname{rank}WW^*=1$. It is therefore isotropic. Over
$\mathbb F_4$ an isotropic nonzero triple has two nonzero entries,
giving the claimed proportionality.

After a column permutation and scaling, the rows have the form

$$
(a_i,s_i a_i,b_i),\qquad s_i\in\{1,-1\},\quad a_i,b_i\in\mu_6.
$$

The two sign classes are equally large by orthogonality. Between
classes $D_{ij}=b_i\bar b_j$, and within a class
$D_{ij}=b_i\bar b_j+2a_i\bar a_j$. For any given partition realized
in this way, the cross entries recover $b$ up to common phase.
The within-class entries recover $a$ up to one phase in each class.
Conversely every relative phase gives the same $D$. Swapping the
first two columns negates this phase, so there are three choices
with the pair marked.

Put $t_i=a_i/b_i$. Orthogonality gives $\sum t_i=0$ in each class
separately. Within a class $N(D_{ij})=|1+2t_i\bar t_j|^2$.
If any norm is outside $\{1,9\}$, some class has two ratios
$t_i,t_j$ not equal up to sign. The graph joining pairs with
$N(D_{ij})\ne1$ is connected on this class, since opposite ratios
can be joined through a third one. There are no edges to the other
class. This recovers the partition since its classes have size $n/2$.
Only one pair of columns can be proportional modulo 2, since a second
pair would make all ratios equal up to sign. Thus the count is three.

Otherwise in each class the $t_i$ are one phase times balanced
signs. The rows give four equally frequent directions, distinguished
by $N(D_{ij})=9$ for a common direction. Choose the relative phase
to make the $t_i$ signs in both classes after a common scaling.
All three column pairs are then proportional modulo 2. Their three
partitions are exactly the three ways of pairing the four directions,
as is seen on the sign rows $(t_i,s_it_i,1)$. Every admissible
partition must pair these directions. For each partition just one
of the three choices makes all three pairs proportional modulo 2.
That common choice was just exhibited, and the other choices
have a unique pair. Thus the count is $1+3\cdot2=7$.


## 4. The only remaining change of basis

Assume now that $\operatorname{rank}D_2\ne1$. For any second
completion $W'=WU$, the unitary $U$ has entries in the fraction
field of $E$, since $U=W^*W'/n$. If integral it is monomial by
the squared lengths of its columns. A prime $\pi$ in a denominator
in lowest terms must divide **every** three-row determinant of
$W$, since any invertible three-row submatrix recovers $U$.

A prime associated to its conjugate cannot occur. Indeed clear
the denominators by a least common multiple $b$. Then $bU$
is nonzero modulo $\pi$, and

$$
W(bU)=bW',\qquad (bU)^*(bU)=N(b)I.
$$

A nonzero column of $bU$ modulo $\pi$ is isotropic and in the
kernel of $W$. At $\delta$ it would be a sign triple making all
rows agree up to sign and $D_3=0$. At 2 it would give the pair
in Section 3. No other inert prime needs consideration. A
nonzero three-row determinant has norm at most 27 by Hadamard's
inequality. Norm 25 is impossible, since two nonorthogonal rows
give an upper bound $3(9-1)=24$ by projection, and three orthogonal
rows give 27.

The remaining possible primes have norm $\ell=7,13,19$.
Indeed the defining polynomial $z^2-z+1$ has a root modulo an
odd prime other than three exactly when the field has a primitive
sixth root. Fix a split prime $\pi$ over $\ell$ dividing every
three-row determinant. No pair of columns can be proportional
modulo $\pi$, since the units have distinct reductions there and
the columns would already be proportional over $E$.

Normalize each row to $(1,u,v)$ by a row scaling. The dependence
over $\mathbb F_\ell$ has the form $1+a u+b v=0$ with $ab\ne0$.
Multiplying the last two columns by units lets us choose $a,b$
from representatives modulo the subgroup $H$ of sixth roots.
Here are the sizes of $(1+aH)\cap(-bH)$ in the two larger fields,
with the same ordering on rows and columns.

$$
\begin{array}{c|c|c|c}
\ell&H&\text{representatives}&\text{sizes}\\ \hline
13&\{\pm1,\pm3,\pm4\}&1,2&
\begin{pmatrix}2&3\\3&3\end{pmatrix}\\[3pt]
19&\{\pm1,\pm7,\pm8\}&1,2,4&
\begin{pmatrix}2&1&2\\1&2&3\\2&3&1\end{pmatrix}
\end{array}
$$

Each intersection element determines at most one pair of units.
Three or fewer directions in a tight frame $W^*W=nI_3$ would
give exactly three orthogonal directions. Indeed scale the three
row representatives by the square roots of their multiplicities
and use the square Gram identity. The resulting determinant norm
for the three original representatives is 27, impossible at either
prime. This excludes both larger fields.

At seven, $\operatorname{rank}D_7<3$ is equivalent to one of
$3-z,3-\bar z$ dividing every three-row determinant of $W$.
Indeed modulo $3-z$ the two factors of $WW^*$ use the two
residue maps, and the product has rank three exactly when both
factors do. At most one of these primes can divide all the
determinants, by $49>27$.

Conjugate throughout if necessary so that $\pi=3-z$. All nonzero
residues are units modulo $\pi$ in the sense that they lift to
sixth roots. Scale columns to make $W\mathbf1=0\bmod\pi$. Set

$$
U=I+\frac{z-2}{3-z}J_3.
$$

It is unitary, acting by one on the zero-sum plane and by
$z^2\bar\pi/\pi$ on the constant line. Thus $WU$ is integral,
hence flat by Section 1, and genuinely different because $U$
is not monomial. Undo the normalizations to obtain a second
completion.

For uniqueness of this alternative, any nonmonomial change from
$W$ can have denominators only at $\pi$. Its inverse, the adjoint,
is integral at $\pi$. The determinant of this inverse is divisible
by $\pi$, since otherwise the change itself would be integral
there. Every nonzero three-row determinant of $W$ has $\pi$-valuation
exactly one by $49>27$. Thus every nonmonomial change has determinant
of valuation $-1$, and in its output the common prime has switched
to $\bar\pi$. Between two such outputs the determinant has valuation
zero at both primes. Applying the same argument to their change of
basis excludes a denominator at $\bar\pi$ as well. They are equivalent.

This proves the second table. All tests are on the prescribed
columns, and all changes of basis act only on the missing part.
