# A matching on triples and 74 orthogonal rows at order 134

We use the [involution construction](involution.md) with
$A=I_{q+1}\otimes F$, where $F$ is the real Hadamard matrix of
order two with first row and column positive. Write $z=e^{\pi i/3}$,
$\omega=z^2$. Blocks and coordinates start at zero.

Suppose $r=4q+2=3m$, so $n=6m+2$. Partition the $r$ positions
into $m$ triples. Choose a $BH(m,6)$ matrix $R$ and start $T$ with

$$
T_0=R\otimes(1,1,1).
$$

The rows of $R$ are ordered in pairs. Put
$V=(I_{m/2}\otimes F)R/2$ and denote its columns by $v_i$.

**Matching test.** A necessary condition for completion is a
perfect matching of the $m$ positions in which each matched
$i,j$ admits a unit $u$ making **both** $v_i+u v_j$ and
$v_i-u v_j$ flat. Equivalently one can pair and rephase the
columns of $R$ so the normalized two-point Hadamard transforms
on both sides give another $BH(m,6)$.

The test is exact for the projection described below, independently
of how the remaining rows of $T$ are chosen. At $m=22$ we give
a starting array of 68 rows for which the projection allows at
most six more. We construct all six simultaneously. This bound
concerns the displayed starting array only.

## 1. Why pairs appear

Write a new row as $(c^*,c^*,d^*)$ and let $y_i$ be the sum of
the three entries of $d$ in triple $i$. By (3) of the
[involution theorem](involution.md) the first $m$ entries of $c$
form the column $c_0=-Vy$. Since $V^*V=(m/2)I$ and $c_0$ is flat,

$$
\|y\|^2=2.
$$

Two is not an Eisenstein norm. Thus up to a common phase
$y=e_i+u e_j$ for distinct $i,j$ and a unit $u$.

Project each new column onto the two copies of the first $m$
coordinates of $c$ and the vectors constant on triples in $d$.
The projected column is the image of $y$ under a fixed linear map
whose Gram is

$$
2V^*V+\tfrac13I=(m+\tfrac13)I=\tfrac n6 I.
$$

The original columns are orthogonal of squared length $n$. Hence

$$
\sum y y^*\ \preceq\ 6I. \tag{1}
$$

For $3m$ new rows equality holds by the trace. Their supports form
a 6-regular multigraph. On each edge $i,j$ the sum of its phases
$u$ vanishes by the off-diagonal equation. Averaging the flatness
of $v_i+u v_j$ over those phases gives, at each coordinate $k$,

$$
|v_i(k)|^2+|v_j(k)|^2=1.
$$

Consequently $v_i-u v_j$ also has modulus one entrywise and
is integral since $2v_j$ is. At the first coordinate the squared
moduli can only be $0,1/4,3/4,1$. Splitting at $1/2$ therefore
makes the graph bipartite. Regularity gives a perfect matching
by Hall's theorem. Conversely, for a matching passing the test
take three copies of each sign on each edge. This realizes
equality in (1) with all $c_0$ flat, as claimed for the projection.

## 2. An explicit choice at 134

Use the order-22 example of [the six-row construction](six.md)
in case A $++$, with its printed order of rows and columns and
no subsequent normalization. Call it $H$. For convenience here
are the exponents of $z$ in that matrix.

~~~
3303330000333300003333
3003000000333333330000
0012420033003300333300
3321510033003333000033
3021240033330000330033
3045420033330033003300
0000001342324202151342
0000003124232420513124
0033334213423242021513
0033332431242324205131
3300333242134213420215
3300332324312431242051
3333004232421315134202
3333002423243151312420
0303030424535120510151
0303034042351502151015
0330305104245351205101
0330301540423515021510
3030035351042401512051
3030033515404210150215
3003302453510451015120
3003304235154015101502
~~~

For $R$ take these row pairs of $H$ in order, multiplying the
second of each pair by $z$.

$$
(0,1),(2,5),(3,4),(6,15),(7,14),(8,17),
(9,16),(10,19),(11,18),(12,21),(13,20).
$$

We claim that even a **single** new row requires
$y=e_0+\epsilon e_1$ with $\epsilon=\pm1$, up to a common phase.
Before the multiplication by $z$ the rows of each pair differ
only by signs. In two selected columns write the contributions
to the first row as $a,b$, including the phase $u$ in $b$.
The two contributions to the second row of $R$ are then
$z\sigma a,z\sigma' b$ with signs $\sigma,\sigma'$.

If the signs agree, the two outputs have unequal magnitudes or
both vanish, since $|1+z|\ne|1-z|$. If they disagree, equal output
magnitudes require
$\operatorname{Re}((a+b)\overline{z(a-b)})=0$, so $a=\pm b$.
Thus the original columns must agree up to signs and a phase, and
their signs must split oppositely on every row pair. Row zero of
$H$ is real so the phase is a sign.

For a short check, the exponents modulo three in rows
$2,6,8,10,12$ separate the columns into the following classes.

| Columns | Residues | Columns | Residues |
|---|---|---|---|
| 0,1 | 00000 | 2,4 | 10000 |
| 3,5 | 20000 | 6,18 | 01101 |
| 7,19 | 00222 | 8,20 | 01110 |
| 9,21 | 02022 | 10,14 | 00111 |
| 11,15 | 02202 | 12,16 | 01011 |
| 13,17 | 02220 | | |

The classes $2,4$ and $3,5$ fail the opposite-sign test in row
pair $(6,15)$. All eight classes starting at 6 or later fail
in $(2,5)$. Columns 0 and 1 do split oppositely in every pair.
This proves the claim. Equation (1) now allows at most three
rows of either sign, by testing on $e_0\pm e_1$.

## 3. Attaining the six

Let $I_+=(2,\ldots,11)$ and $I_-=(12,\ldots,21)$.
For $t=+1,-1$ form a $6\times22$ matrix $U_t$ from the first
six rows of $H$. In positions $(0,1,I_t)$ put the following
columns, in order, filling the other positions with the remaining
columns in increasing order.

$$
6,14,\ 7,15,\ 8,9,\ 16,17,\ 10,11,\ 18,19.
$$

Multiply rows 1 and 3 by $z$. Define the remaining 12 rows of $T$
by stacking the two arrays

$$
T_t=U_t\otimes(1,\omega^t,\omega^{2t}).
$$

Fourier orthogonality gives $TT^*=66I$. This specifies the initial
68 rows via the involution theorem with $q=16$. For example, use
$\mathbb F_2[x]/(x^4+x+1)$ and $\chi(x)=\omega$ in its matrix
$K$. The polynomial has no linear or irreducible quadratic factor,
and $x$ has order 15 since neither $x^3$ nor $x^5$ is one.

For each $\epsilon=\pm1$ and $a=0,1,2$, define a column $d$ on
the triples with inner coordinate $l=0,1,2$ by

$$
\begin{aligned}
d_{0,l}&=1-2{\bf1}_{l=a}, & d_{1,l}&=\epsilon d_{0,l},\\
d_{I_t,l}&=\omega^{t(a-l)} b_\epsilon,&
b_\epsilon&=(1,\epsilon,1,-1,\epsilon,-\epsilon,
                 1,-1,\epsilon,-\epsilon)^T .
\end{aligned}
$$

Set $c=-ATd/2$. The first part $c_0$ is flat as verified above.
In the first six rows of $H$ the columns numbered $6,8,\ldots,20$
equal their immediate successors. Writing $U_t[I_t]$ for the
columns indexed by $I_t$, we have

$$
U_t[I_t] b_\epsilon=U_t(e_0+\epsilon e_1),\qquad
T_t d=\omega^{ta}U_t(e_0+\epsilon e_1).
$$

The second identity uses coefficients $-2$ from the two exceptional
triples and $3$ from the regular ones. In columns 6 and 14 of $H$
the ratios on the first six rows alternate between $1$ and $-1$.
Thus each remaining pair of $Td$ has one zero and twice a unit,
making the rest of $c$ flat as well.

Finally the two signs give orthogonal families since the first two
columns of each $U_t$ are orthogonal, $V^*V=11I$ and
$b_+^*b_-=0$. For the same sign and distinct $a,a'$ put
$\rho=\omega^{a'-a}$. The inner product of the two copies of $c$
is $44+12(\rho+\bar\rho)$. The contribution from $d$ is
$-2+30(\rho+\bar\rho)$. These sum to zero. This proves the
$74\times134$ assertion and attains the upper bound.

The 17 sums used in the reduction modulo two of
[Section 3](involution.md) are independent here. The first eleven
span one copy of the row space of $H$ modulo two, since before
multiplication by $z$ the two members of each pair reduce to
the same row. That space has dimension eleven by
[self-duality](completion.md). For each $U_t$ the three sums
are independent already in columns inherited from $0,2,3$ of
$H$, by the displayed digits. The three Fourier rows stay
independent in $\mathbb F_4$.
