# An arithmetic test for sparse overlaps among closest neighbours

Consider a finite rational metric with centre $X$ and all other
points at distance one from $X$. We ask for a realization by
ternary Hadamard matrices in the fixed-label normalized Hamming
metric. We give an exact algorithm when the remaining distances
are either one or sufficiently close to two. There is no assumption
that a minimum change consists of one rectangle.

The graph of unit edges among the neighbours must be a matching.
Indeed [the argument with directed triangles](determinant-cycles.md)
shows that a unit triangle is obtained by multiplying a single
rank-one rectangle by all three third roots. Given two of its
matrices the third is unique.

Collapse each matched pair to a vertex and keep all singletons.
Write $i$ for a vertex and $Y_i$ for a chosen representative.
Call vertices with two members **paired**. Assign a sign to each
neighbour, opposite on each pair. We want nonnegative rational
numbers $c_{ij}$ such that for any two neighbours at distinct
vertices $i,j$ the prescribed distance is
$$
 \begin{cases}
 2-2c_{ij} &\text{equal signs},\\
 2-c_{ij} &\text{opposite signs}.
 \end{cases} \tag{1}
$$
This is a finite test by trying the sign choices. Put $c_{ii}=0$
and use the graph of **positive** $c_{ij}$.

**Theorem.** Any realization gives a sign choice satisfying
(1) and the two arithmetic conditions below.

1. On every cycle the product of its weights $c_{ij}$ is a square
   or three times a square in $\mathbb Q$.
2. On every cycle of the induced graph on paired vertices the
   product is a square in $\mathbb Q$.

Conversely, given one such choice, the conditions are sufficient if
$$
 \max_i \sum_{j\ne i}\sqrt{c_{ij}}<1/18. \tag{2}
$$
If all vertices are paired, $1/18$ can be replaced by $1/3$.

Thus the test decides existence when the above unit edges form
a matching, all distances are at most two and
$\max_i\sum_{j\ne i}\sqrt{2-d(Y_i,Y_j)}<1/18$. In the case of
all singletons we can instead use (2) with $c_{ij}=1-d(Y_i,Y_j)/2$
and no sign search. Indeed changing a sign multiplies or divides the
weights across a cut by two, leaving each cycle product unchanged
modulo rational squares. In both tests it suffices to check
fundamental cycles of the indicated graphs.

For example take a centre and three singletons at pairwise distance
$2-2/5000$. This is a rational weighted Hamming metric by taking a
private coordinate of weight $1/5000$ for each pair and weight
$1-2/5000$ for each singleton, then changing the private singleton
coordinate and the two incident pair coordinates. Any two singletons
can be realized with the centre. But the full metric is impossible
since the product on the triangle has square class two. Replacing
$1/5000$ by $3/10000$ instead gives an attainable metric, which
becomes impossible if every singleton must also have a twin with
the corresponding opposite-sign distances.

## 1. The local structure of a minimum change

By the [minimum-distance theorem](second-distance.md), a change
at vertex $i$ consists of $m_i=1$ or $3$ disjoint rank-one
rectangles, of the same dimensions within that vertex. For a paired
vertex $m_i=1$. The sign specifies the common multiplier $\omega$
or $\bar\omega$. The union of the changed rectangles has area $n$,
so the intersection area for two vertices is $nc_{ij}$ as in (1).

Take row and column labels $a,c$ in $\mathbb F_3$ for three
rectangles, or the sole label zero for one rectangle.
Each row group has size $x_i$ and each column group size $ny_i$,
where $m_i x_i y_i=1$. Use $U_i,V_i$ for the normalized phase
indicators of the row and column groups, respectively. On the
**entire box** of these groups the entries of $X$ have the form
$$
 \alpha_i(A)G_i(a,c)\overline{\beta_i(B)},\qquad
 G_i(a,c)=\begin{cases}
 1 & m_i=1,\\
 \omega^{-\epsilon_i(a-c)^2} & m_i=3,\quad
    \epsilon_i=\pm1\text{ the sign of }Y_i .
 \end{cases} \tag{3}
$$
Here $A,B$ denote a physical row and column, and $\alpha_i,\beta_i$
are the third-root phases used in the indicators.
Indeed the minimum forces equality in the bound by the block
sizes in the [compression proof](second-distance.md). Thus the
cross blocks are constant after the same phase normalization.
In order three the Hermitian matrix $C$ in that proof has zero
diagonal, unit off-diagonal entries in $\mu_3$, and $C^2-C=2I$.
The off-diagonal equation says the product of the phases around
the triangle is one. Absorbing row and matching column phases
gives $C=J-I$, which proves (3). In particular
$$
 (X/\sqrt n)V_i=U_i H_i,\qquad H_i=G_i/\sqrt{m_i}.
$$

## 2. Why the only extra square class is three

For two vertices of positive overlap, let $E$ be the set of label
pairs $(a,b)$ whose row groups meet and $F$ the set of pairs
$(c,d)$ whose column groups meet. Write $P=U_i^*U_j$, $Q=V_i^*V_j$.
We have $P=H_i Q H_j^*$. On any row intersection the phase ratio
$\bar\alpha_i\alpha_j$ is constant by evaluating (3) at a shared
column. The analogous assertion holds on each column intersection.
Thus $P,Q$ have supports precisely $E,F$. For $e=(a,b)\in E$ and
$f=(c,d)\in F$ the two expressions (3) for the same entry give
$$
 \operatorname{phase} P_e
   =G_i(a,c)\overline{G_j(b,d)}\operatorname{phase} Q_f .
 \tag{4}
$$
Here $\operatorname{phase} z=z/|z|$ for nonzero $z$.
All terms in $P_e=(H_i Q H_j^*)_e$ have the same phase.
Applying the inverse relation too shows that the moduli are
constant on $E$ and on $F$, with $|E|\,|F|=m_i m_j$.
The row intersections therefore have common mass $r$ (ordinary
size), and the column intersections have common mass $s$ (size
divided by $n$). Substitution into the aligned sum gives
$$
 r=|F|s x_i x_j,\qquad c_{ij}=|E\cap F|rs,\qquad
 c_{ij} x_i x_j=\frac{|E\cap F|}{|F|}r^2 . \tag{5}
$$

Each of $|E|,|F|$ is a power of three. So is $|E\cap F|$.
The only case needing proof is $m_i=m_j=3$ and $|E|=|F|=3$.
Taking the mixed difference of the exponents in (4) on two rows
and two columns gives
$$
 \epsilon_i(a-a')(c-c')-\epsilon_j(b-b')(d-d')=0
 \quad\text{in }\mathbb F_3 .
$$
The two difference spans are perpendicular in a nondegenerate
pairing. Each is nonzero, so both are lines. Hence $E,F$ are
affine lines, meeting in one or three points since the overlap
is positive. This proves the claim. Multiplying (5) around a cycle
proves both arithmetic restrictions, since paired vertices have
only one label.

## 3. Choosing the incidence sets

Conversely mark some edges for a factor of three so that the
modified weights $3^{t_{ij}}c_{ij}$, $t_{ij}=0,1$, have square
product around every cycle, marking no edge between paired vertices.
Indeed initially take $t_{ij}$ to be the parity of the power of
three in $c_{ij}$. By the first condition this works on cycles.
On the paired subgraph these bits sum to zero around every cycle.
Thus there are vertex bits with those edge differences, obtained
by propagation along a spanning forest. Extend the vertex bits by
zero outside the paired subgraph and add their edge differences
modulo two to the initial marks.

Set $m_i=1$ at paired vertices and $m_i=3$ elsewhere. Propagate
positive rational heights $x_i$ on a spanning forest so that
$3^{t_{ij}}c_{ij}x_i x_j$ is a rational square on every edge.
For example start at one and multiply by the modified edge weight
along each tree step. The cycle condition handles the remaining
edges. Multiply the heights independently by rational squares to
bring each arbitrarily close to $1/\sqrt{m_i}$. Put
$y_i=1/(m_i x_i)$.

Make shared row and column atoms for each edge $ij$ separately.
Use the following sets of label pairs, interchanging endpoints
first if necessary. Write $L=\mathbb F_3\times\{0\}$,
$L'=\{0\}\times\mathbb F_3$, and $O=\{(0,0)\}$.

| $(m_i,m_j)$ | mark | $E$ | $F$ |
|---|---:|---|---|
| $(1,1)$ | 0 | $O$ | $O$ |
| $(1,3)$ | 0 | $L'$ | $O$ |
| $(1,3)$ | 1 | $O$ | $L'$ |
| $(3,3)$ | 0 | $O$ | $\mathbb F_3^2$ |
| $(3,3)$ | 1 | $L$ | $L'$ |

Always $|E\cap F|=1$. Give each row atom in $E$ mass
$r=\sqrt{|F|c_{ij} x_i x_j}$ and each column atom in $F$ mass
$s=c_{ij}/r$. These are rational by the marks. Set phases
$\alpha_i=\beta_i=1$ on these atoms and choose
$\alpha_j,\beta_j$ to satisfy (4) with phases of $P,Q$ equal to
$\alpha_j,\beta_j$. This is immediate if one set has size one,
by fixing its phase and solving for every phase on the other side.
On the last line take $\alpha_j(a,0)=G_i(a,0)$,
$\beta_j(0,d)=G_j(0,d)$. Thus the two prescriptions in (3) agree.

Complete each row group $(i,a)$ to mass $x_i$ with a private atom
and each column group $(i,c)$ to mass $y_i$ likewise. Give these
atoms phase one. Write $l,m$ for the maximum fractions already
shared in a row and column group, respectively, and put
$X_*=\max_i m_i x_i,\ Y_*=\max_i m_i y_i$. We can ensure
$$
 l,m<1/3,\qquad 4lm X_*Y_*<1. \tag{6}
$$
Indeed in the limit $x_i=y_i=1/\sqrt{m_i}$ a single edge contributes
to each group at most $3\sqrt3\,\sqrt{c_{ij}}$ of its mass. To see
this, the largest fractions on the five lines of the table, in
units of $\sqrt{c_{ij}}$, are respectively
$1,3^{3/4},3^{3/4},3,3\sqrt3$ by substitution.
As $X_*,Y_*\le\sqrt3$ in the limit, (2) gives (6) by continuity.
If all vertices are paired, only the first line of the table
occurs, with limiting fraction $\sqrt{c_{ij}}$ and
$X_*=Y_*=1$ in the limit. This proves the claimed $1/3$ version.

Use $U_i,V_i$ again for the normalized phase indicators, now in
the Hilbert spaces with the stated masses. They satisfy
$$
 U_i^*U_j=H_i V_i^*V_j H_j^*. \tag{7}
$$
Indeed on $E$ equality holds by (4) and (5). The Frobenius norms
of the two sides coincide since
$|E|r^2/(x_i x_j)=|F|s^2/(y_i y_j)$. Thus no entry outside $E$
can remain. On nonedges both sides vanish.

## 4. Completing the kernel

Let $r_A,s_B$ be the masses of all atoms, private or shared.
For a kernel $K$ use
$(Tf)_A=\sum_B K_{AB}s_B f_B$.
Aim for
$$
 T V_i=U_i H_i,\qquad T^*U_i=V_i H_i^*. \tag{8}
$$
Whenever $A,B$ have a common vertex prescribe (3) on $K_{AB}$.
Then the corresponding equation of (8) is automatic because
$\sqrt{y_i}=1/\sqrt{m_i x_i}$. Put zero on remaining shared
row by shared column positions. Enforce the first equation of (8)
for every shared row by solving for each private column. Enforce
the second for every shared column similarly. Finally use the first
equation on the private rows too. Each still unknown entry occurs
in a single sum with nonzero coefficient. Its modulus is at most
$1/2$, since the coefficient is the private mass up to a common
normalization and the other terms use at most half that mass by
(6). All entries are in $\mathbb Q(\omega)$, since in these new
equations the right side is zero and the common normalization
cancels. The prescribed entries are unchanged.

The second equation on the private columns follows as well.
Indeed $U_i^* T V_j=U_i^* U_j H_j=H_i V_i^* V_j$ by (7).
The difference $U_i^*T-H_i V_i^*$ is supported only on private
columns, with one such column per group of $V_j$. Thus its product
with every $V_j$ vanishing forces the difference itself to vanish.
This proves (8), hence $T$ is isometric on the span of the column
indicators and maps its perpendicular complement into that of the
row indicators.

## 5. The norm away from the indicators

For clarity write $i\in A$ if row atom $A$ belongs to some group
at vertex $i$, and similarly $j\in B$. Write $p(B,j)$ for the
private column in the group of $B$ at $j$. For $f$ perpendicular
to all column indicators, eliminate its private coordinates by
the zero-sum equations. At shared rows this gives
$$
 (Tf)_A=\sum_{B\ \mathrm{shared}} D_{AB}s_B f_B,\qquad
 D_{AB}=K_{AB}-\sum_{j\in B}K_{A,p(B,j)}\overline{\beta_j(B)}.
$$
If $A,B$ have a common vertex the corresponding term of the last
sum is exactly $K_{AB}$ by (3). If they have none then $K_{AB}=0$.
Thus, identifying the atoms with their two-element vertex sets
only inside the brackets,
$$
 |D_{AB}|\le [A,B\text{ have both vertices in common}]
             +\sum_{j\in B\setminus A}|K_{A,p(B,j)}|. \tag{9}
$$
For $j\notin A$ the last entry is bounded by the total mass of
shared columns in the indicated group at $j$ meeting a vertex
of $A$, divided by the group's private mass. This follows from
the first equation of (8).

Fix $A$ with vertices $i,k$. The weighted row sum of the first
term of (9) is the total mass $w$ of columns shared by $i,k$.
For the remaining terms sum first over $B$ in each group at $j$.
The shared mass divided by the private mass is at most $1/2$,
so these terms contribute at most half the mass of all columns
shared between $\{i,k\}$ and other vertices. The total row sum is
therefore at most
$$
 w+\tfrac12(2mY_*-2w)=mY_*.
$$
Conversely for fixed $B$ the first term costs at most $l X_*$.
For each $j\in B$, use the bound after (9) and sum first over
the shared columns in the given group at $j$. Each such column
meets at most $l X_*$ mass of shared rows avoiding $j$, since
these must contain its other vertex. The ratio of shared to
private column mass gives the bound $l X_*/2$ per $j$.
The weighted column sum is thus at most $2l X_*$.

Weighted Cauchy–Schwarz now gives
$$
 \sum_{A\ \mathrm{shared}} r_A |(Tf)_A|^2
 \le 2lm X_*Y_* \sum_{B\ \mathrm{shared}}s_B |f_B|^2.
$$
Private rows cost at most the same again. In each row group
the private contribution is at most half the shared contribution
by Cauchy–Schwarz on the zero-sum equation for $Tf$. Each shared
row occurs twice. Thus (6) proves the contraction on the complement.

## 6. Realization

Multiply both sets of masses by a common positive integer $h$
clearing denominators and expand $K$ to constant blocks of these
sizes. Its norm is $h$ by the weighted calculation. The entries
are in the triangle of third roots, so use the
[rectangular norm theorem](rectangular-lift.md) at scale $h^2$.
Every box from (3) is constant on its component blocks because
its prescribed values are third roots. The normalized indicator
spaces for that vertex are mapped unitarily onto one another by
the normalized Hadamard matrix, since their compression $H_i$ is
already unitary. Changing the diagonal rectangles by the prescribed
multiplier simply replaces $G_i$ by another ternary Hadamard
matrix. In order three its diagonal becomes $\omega^{\epsilon_i}$
and its other entries stay $\omega^{-\epsilon_i}$, so two distinct
rows still have inner product $1+\omega+\omega^2$. In order one
both signs are available. Each change is made separately from $X$.
If the lift has block side $u$, the order is $n=h^2u^2$ and the
total area changed by vertex $i$ is $n m_i x_i y_i=n$. The
pairwise overlap is $nc_{ij}$ by (5). This proves (1) and the
theorem.
