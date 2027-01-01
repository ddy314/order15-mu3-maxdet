# An explicit common basis at order 85

Here is a way to build 42 blocks of full centered rank at both
primes. It uses seven vectors of length 14. Each of the other
eight blocks in the construction is recovered by the individual
tests in [the common basis theorem](half.md). We also determine
why these particular vectors stop at 50 blocks.

Use the [15-row border](divisible.md), and label the fourteen
types by two copies of $\mathbb Z/7$. Let $\zeta=\exp(2\pi i/5)$,
$\alpha=\zeta+\zeta^{-1}$, $\beta=\zeta^2+\zeta^{-2}$, so

$$
\alpha+\beta=\alpha\beta=-1,\qquad
\alpha^2=1-\alpha,\qquad \beta^2=1-\beta.
$$

Write $D=\{3,5,6\}$ and $a=(0,1,2,3,3,2,1)$ indexed from zero.
Use two circulants $U,V$ of order seven, with entries at
$s=\text{column}-\text{row}$ given by

$$
u_s=\alpha(1-2[\,s=0\,])\zeta^{a_s},
\qquad v_s=\beta\zeta^{2[\,s\in D\,]} .
$$

These letters denote interior matrices here. To read off binary
rows take $a_s+\{\pm1\}$ in the first half, complementing when
$s=0$, and $2[\,s\in D\,]+\{\pm2\}$ in the second half. Develop
each row by the five simultaneous shifts of these sets.

## 1. Verifying the construction

The signed difference counts for $a_s-a_{s-j}$ with signs
$(1-2[s=0])(1-2[s=j])$ are $(1,1,0,0,1)$ in residues
$0,1,2,3,4$ for each $j=1,2,3$, by reading the word. Reversal
gives the other three shifts. Hence the off-diagonal product
in $UU^*$ is $\alpha^2(1+\alpha)=\alpha$. For $V$ the set $D$
meets each nonidentity translate in one point. This gives
$\beta^2(3+2\beta)=-\alpha$. On the diagonal the products are
$7\alpha^2$ and $7\beta^2$, respectively. Thus

$$
UU^*=7I+\alpha(J-8I),\qquad UU^*+VV^*=21I.
$$

The [trace and development theorem](cyclotomic.md) yields
35 interior rows, one orbit for each type in the first half.
Together with the border they give 50 blocks.

The first product is invertible modulo both three and seven.
On the quotient by the constant line it acts by $7-8\alpha$
and on that line by $7-\alpha$. At three, $\alpha$ is not in
the prime field, since $x^2+x-1$ has no root there. At seven,
$\alpha$ is a unit. Thus $[U\mid V]$ has both ranks seven.

Any four shifts per type now give 28 independent rows on the
contrasts, by [Section 4](cyclotomic.md). Add 14 border rows,
omitting any one in the last seven positions of the border.
All border rows project to zero on the contrasts. On the first
15 points their centered rows are the corresponding rows of

$$
L=\operatorname{diag}(I_8,J_7-I_7)
\quad\text{at three},\qquad L-J_{15}\quad\text{at seven}.
$$

The respective kernels are spanned by $(0_8,\mathbf1_7)$ and
$(\mathbf1_8,-\mathbf1_7)$, by the two block equations.
Since both matrices are symmetric, omitting the stated row
gives independence. This proves both ranks 42.

## 2. Why an extra block would force a whole design

Any solution beyond the 50 blocks has one of the last seven
types. Indeed the first five rows of each used type exhaust
it, since the projected Gram within a type is
$21(I-J/5)$ and a sixth row would make it indefinite.
All solutions are mutually compatible by the rank argument.

On interior rows we can shift the labels in both seven-sets
simultaneously and translate all five-sets simultaneously.
After changing a type we attach its prescribed 15 entries again.
These operations preserve the group counts and all intersection
conditions with the original 35 rows. Thus a single additional
row would give 35, one free five-orbit in each remaining type.
We would obtain a full cyclotomic matrix

$$
\begin{pmatrix}U&V\\ P&Q\end{pmatrix}
$$

with $P,Q$ also circulant. This deduction imposed no symmetry
on an individual candidate.

## 3. The lower two circulants

Represent a circulant of first row $f_s$ by $F(X)=\sum_s f_s X^s$
modulo $X^7-1$. The star conjugates coefficients and inverts $X$.
From the column Gram, using commutativity, we get
$PP^*=VV^*$. The diagonal $7\beta^2$ forces every entry of
$P$ to be of the form $\beta\zeta^{b_s}$ by the two possible
magnitudes and the prescribed signs.

At $X=1$ the equality of norms reads

$$
\left|\sum_s\zeta^{b_s}\right|^2
=|4+3\zeta^2|^2=25+12\beta.
$$

The difference counts therefore equal $(25,0,12,12,0)$.
Indeed the total is 49 on both sides and the only relation
on the five powers is their sum. Thus no occupied residues
are adjacent. There are two, of multiplicities four and three,
since their product is 12. Translate the five-sets of the
lower rows to put the more frequent residue at zero. Then

$$
P(1)=\beta(4+3\zeta^{b}),\qquad b=2\ \text{or}\ -2.
$$

The cross equation $PU^*+QV^*=0$ forces $\overline{V(1)}$
to divide $P(1)$ in $\mathbb Z[\zeta]$. Indeed the two conjugate
entries $\overline{U(1)},\overline{V(1)}$ generate the unit
ideal, since their ideal contains 21 and also
$(7-\alpha)(7-\beta)=55$ by $|U(1)|^2=7-\alpha$.
The choice $b=2$ would give $\overline{V(1)}\mid V(1)$,
hence $\overline{V(1)}\mid 3\beta(\zeta^2-\zeta^{-2})$.
The absolute norms of divisor and dividend are 181 and 405,
respectively, by $|V(1)|^2=14+\alpha$ and the norm 5 of
$1-\zeta$. This is impossible. Hence $b=-2$.

Write $E$ for the three labels with the less frequent residue.
We show $E$ must be a translate of $-D$. Reduce in an algebraic
closure of $\mathbb F_2$, mapping $\zeta$ to a primitive fifth
root. For a primitive seventh root $\xi$, the sums on $D$ and
$-D$ at $\xi$ add to $-1$ and have product 2 by the difference
counts. Choose $\xi$ or its inverse so the sum on $-D$ vanishes.
Then $V^*(\xi)=0$, while $(UU^*)(\xi)=1$. The cross equation
implies $P(\xi)=0$, so

$$
\sum_{s\in E}\xi^s=0,
$$

since $\beta(\zeta^{-2}-1)\ne0$ in this reduction.
There are at most seven such triples, as any of the 21 pairs
determines at most one third element. The seven translates of
$-D$ give them all.

It follows over the original cyclotomic ring that $P=X^j V^*$
for some $j$. The cross equation gives $Q=-X^j U^*$ by
cancelling $V^*$ over $\mathbb C$, valid since the eigenvalues
of $VV^*$ are $14+\alpha$ and $14+8\alpha$, both positive.
But $-X^j U^*$ has six negative entries per row in the
cyclotomic alphabet, whereas $Q$ must have just one by its
residues modulo $1-\zeta$. This proves the claimed stopping
point for this choice of the seven vectors.
