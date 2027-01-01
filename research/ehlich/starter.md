# One full group of 73 binary columns at order 511

In the [incidence formulation](completion.md) a column has weight
247. Two columns of the same type meet in 120 positions and two
of different types in 119. We construct all 73 columns of one type.
We also give the exact space in which to continue the construction.
The [second group](two-groups.md) realizes another 73 columns
simultaneously using the three repeated blocks below.

Index groups by $\mathbb F_7$ and positions in a group by
$\mathbb F_{73}$. Take the table

$$
Q_{ij}=\begin{cases}
46&i=j,\\
36&i-j\in\{1,2,4\},\\
31&\text{otherwise}.
\end{cases}
$$

This is the [skew construction](arithmetic.md) with $(a,b)=(25,-5)$.
It has line sums 247 and $Q^TQ=QQ^T=200I+8687J$.

**Results.** The 73 columns below pass the simultaneous local
integrality test with **every** choice of maximal isotropic subspace
containing their projections. The remaining choice is a maximal
isotropic subspace of a split space of dimension 360. Among all
these choices the proportion allowing even one further binary column
is less than $2^{-739}$. This bound concerns subspaces with the
specified columns and table. It leaves open whether any of them
give a full design.

## Four differences suffice

In $\mathbb F_{73}^\times$ take $U=\langle2\rangle$,
$V=\langle8\rangle$ and $U_i=5^i U$. The orders of $U,V$ are
nine and three, respectively. We have $5^8=2$, $5^{24}=8$ and
$5^{36}=-1$, so 5 generates the group. Put

$$
\begin{aligned}
D&=U_0\cup U_1\cup U_4,\\
P&=U_0\cup U_2\cup U_4\cup U_6,\\
E_r&=\{0\}\cup U_0\cup U_1\cup U_5\cup 3\cdot2^r V
\qquad (r=0,1,2).
\end{aligned}
$$

Here $3=5^6$ and $P$ is the set of nonzero squares.
For each $t\in\mathbb F_{73}$ take one column with supports

| Row group | Support |
|---|---|
| $0$ | $D^c+t$ |
| $1,2,4$ | $P+t$ in each group |
| $3,6,5$ | $E_0+t,E_1+t,E_2+t$ respectively |

The sizes are $46,36,31$ as required for type zero.
For a set $S$ write $f_S(h)=\#\{x\in S:x+h\in S\}$.
The sum of the seven counts is even as a function of $h$ and
is unchanged on multiplying $h$ by two, since this cycles the
three $E_r$. Thus the index of $\langle-1,2\rangle$ leaves
only four differences to check. The entries below follow by
adding $h$ to the listed cosets, using
$U=\{1,2,4,8,16,32,64,55,37\}$ and $3V=\{3,24,46\}$.

| Set | $1$ | $5$ | $25$ | $52$ |
|---|---:|---:|---:|---:|
| $D$ | 12 | 9 | 10 | 8 |
| $P$ | 17 | 18 | 17 | 18 |
| $E_0$ | 13 | 11 | 13 | 13 |
| $E_1$ | 13 | 13 | 13 | 11 |
| $E_2$ | 12 | 14 | 14 | 15 |
| $19+f_D+3f_P+\sum_r f_{E_r}$ | 120 | 120 | 120 | 120 |

The 19 is $73-2\lvert D\rvert$ from complementation.
Consequently the resulting $511\times73$ array $A$ has
$A^TA=127I+120J$. We use translation symmetry only for this
first group. A full array preserving the translations would
contradict the [symmetry obstruction](README.md).

## Eliminating three blocks in a further column

Write $A_i$ for the row blocks of $A$ and
$R=A_1=A_2=A_4$. Since $P=-P$, the second row of the count table
gives

$$
R=R^T,\qquad R(R+I)=18(I+J),\qquad
R^{-1}=(2R+2I-J)/36.
$$

For any further type $j\ne0$, choose just four binary vectors
$b_i$ of weights $Q_{ij}$, for $i\in F=\{0,3,6,5\}$. Compute

$$
y=R^{-1}\left(119\mathbf1-\sum_{i\in F}A_i^T b_i\right). \tag{1}
$$

A column extending these choices exists exactly when $y$ has
entries in $\{0,1,2,3\}$ and, writing $c_s$ for the number of
entries equal to $s$, the three required weights satisfy

$$
c_3\le Q_{ij}\le73-c_0\qquad (i=1,2,4). \tag{2}
$$

Indeed the 73 intersections ask precisely for $b_1+b_2+b_4=y$.
Summing (1) using $Q_{\cdot0}^T Q_{\cdot j}=119\cdot73$ gives
the correct total of the three weights. To split the sum, arrange
the weights in decreasing order $w_1,w_2,w_3$. The first row needs
$w_1\le\sum_x\min(1,y_x)$ and the first two need
$w_1+w_2\le\sum_x\min(2,y_x)$. These are exactly (2).
They suffice by the integral flow theorem. Send the three weights
from the source to the rows, use capacity one from every row to
each position and use capacity $y_x$ from position $x$ to the sink.
For any subset of $a$ rows on the source side of a cut, the least
cut capacity is the sum of the other weights plus
$\sum_x\min(a,y_x)$. The inequalities cover all such cuts.

## The remaining 360 dimensions

Use the [projection](completion.md) $\pi$ subtracting the mean
within each row group. Work over $\mathbb F_{127}$ and put
$W=\mathbf1^\perp\subset\mathbb F_{127}^{73}$. The projected
columns span

$$
T=A W\ \subset W^7 .
$$

In fact $\pi A=A(I-J/73)$ by the row sums in each circulant block.
This is an isotropic space of dimension 72, by $A^TA$ and the
invertibility of $R$ modulo 127. The ambient form is split of
dimension 504, so the maximal isotropic subspaces $C$ containing
$T$ correspond to maximal isotropic subspaces $C/T$ of the
split space $T^\perp/T$ of dimension $504-2\cdot72=360$.

Here are explicit coordinates. For $u\in T^\perp$ we have
$\sum A_i^T u_i=0$ since this sum lies in $W$ and is perpendicular
to $W$. Subtract $AR^{-1}u_4$ from $u$. This picks the unique
representative with $u_4=0$. Then $u_1$ and the four $u_i$ for
$i\in F$ are free in $W$, with

$$
u_2=-u_1-R^{-1}\sum_{i\in F}A_i^T u_i .
$$

Use the ordinary dot product of these representatives. Thus to
complete this group one can choose a 180-dimensional totally
isotropic space in five copies of $W$ with this form. Keep all
columns from (1) and (2) whose projections give a class in that
space. The [completion theorem](completion.md) makes **any 431**
such distinct columns sufficient. They are automatically compatible
and $73+431=504$. Conversely a full completion gives such a space.

## How much the local tests leave open

The six positive numbers of missing columns are all 73. At the
only prime to test, 73, the six deficit vectors are $H Q e_j$
for $j\ne0$, where $H$ is the matrix of row group indicators.
They are independent since $H$ is injective and
$Q^TQ\equiv200I\bmod73$. By the [rank criterion](marked.md)
every $C$ above can occur with the given 73 columns in an exact
rational completion integral at any prescribed finite set of primes.

Now take $C/T$ uniformly among maximal isotropic subspaces.
No further column $b$ of another type can have $\pi b\in T$.
Indeed its three projected blocks on $1,2,4$ would be equal modulo
127, so the differences of the binary blocks are constant modulo
127 and thus constant as integers. All the blocks have weights
strictly between 0 and 73, so they must be identical. But no column
$j\ne0$ of $Q$ has $Q_{1j}=Q_{2j}=Q_{4j}$.

A fixed nonzero isotropic vector of a split $2a$-space over
$\mathbb F_p$ belongs to a uniform maximal isotropic subspace
with probability $1/(p^{a-1}+1)$. To see this, count the
nonzero solutions of $x^Ty=0$ in two copies of $\mathbb F_p^a$.
There are $(p^a-1)(p^{a-1}+1)$ in all and $p^a-1$ in each maximal
subspace. Every such vector occurs equally often, by extending it
to a hyperbolic basis.

Each candidate that can occur therefore costs probability
$1/(127^{179}+1)$. There are at most $2^{511}$ binary vectors,
so a union bound gives

$$
\Pr(\text{any further column})\le
\frac{2^{511}}{127^{179}+1}<2^{-739}.
$$

Indeed $(1-1/128)^{64}>1/2$, hence $127^{179}>2^{1250}$.

Even the [root test](roots.md) shows the scarcity before imposing
binary entries. There are at most $2^{254}\binom{511+254}{254}$
integral vectors of squared length 254, by bounding the sum of
absolute values by 254 and assigning signs to nonzero coordinates.
For each vector whose residue is outside $T$, membership in $C$
has at most the same probability as above. Thus with probability
greater than $1-2^{-231}$, **all** the roots in the lift of $C$
already reduce into $T$. In particular their residues cannot
generate $C$, which full root rank would force. The issue is
constructing an exceptional subspace, even with a full group fixed.
