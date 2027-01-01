# Completion from one isotropic subspace at 511

Keep the notation $H,m,p,K,Q$ of [the root lattice construction](roots.md).
In particular $m=73$, $p=127$, and $Q$ is **any** integral table satisfying

$$
Q\mathbf1=Q^T\mathbf1=247\mathbf1,\qquad
Q^TQ=QQ^T=200I_7+119mJ_7.
$$

Write $q_j=Qe_j$. A column of type $j$ is a binary vector $b$ with
$H^Tb=q_j$. Its weight is 247. A partial array uses at most 73
columns of each type. It is compatible if distinct columns meet in
120 positions for equal types and 119 for different types.
A full compatible array gives equality by the argument below.

**Theorem.** With the table and labeled row groups fixed, the following
statements hold without any assumption on the automorphism group.

* Every compatible partial array missing at most seven columns extends.
* If exactly eight columns are missing, write $r_j$ for the number
  missing of each type and $d=247\mathbf1-\sum b$ for the deficits
  of the row sums. Completion is possible exactly when at least one
  entry of $r$ or $d$ is odd.
* Whenever at most nine columns are missing, a completion, if it exists,
  is unique up to reordering the new columns.
* Fix any maximal totally isotropic subspace $C$ of the blockwise
  zero-sum space modulo 127. Collect **all** columns of all seven
  types with
  $$
  \pi b\bmod p\in C,\qquad \pi=I-K/m.
  $$
  These columns are automatically compatible and their total number
  is either 511 or at most 503. A solution exists exactly when
  some table and some $C$ give at least 504 columns.

The last assertion replaces a selection of mutually compatible columns
by a count. Fractions with denominator $m$ have their usual meaning
modulo $p$.

## Pairwise tests disappear

For columns of types $j,k$, the dot product of the projections is

$$
(\pi b)^T\pi b'=b^Tb'-119-(200/m)\delta_{jk}. \tag{1}
$$

For columns already compatible, this is zero modulo $p$, including
self-pairings. Conversely, assume the projections lie in one totally
isotropic subspace. In the same type the intersection is
$120\bmod127$, hence 120 or 247. The latter forces equality of the
columns. In different types (1) is an integral multiple of 127 with
absolute value bounded by $127(1-1/m)$ by Cauchy–Schwarz. It vanishes.

In each type the projected Gram matrix on $t$ columns is
$p(I_t-J_t/m)$. Positivity gives $t\le m$. A full collection therefore
uses every type exactly $m$ times. The projected columns in each type
sum to zero, so $AH=HQ$ for the assembled matrix $A$. The type
conditions give $A^TH=HQ^T$. On $\ker H^T$ the column Gram is $pI$
and on the block constants the table gives (2) of the
[root lattice construction](roots.md). Thus both Gram matrices and
both line sums are as required there.

For a partial array the projected residues span a totally isotropic
subspace, which we may extend to dimension 252. For clarity, the
ambient space has dimension 504 and determinant $73^7$ modulo 127.
The latter is a square since $33^2\equiv73\pmod{127}$.
A nondegenerate form of dimension $2a$ over an odd finite field is
split when its determinant has square class $(-1)^a$. Indeed any
diagonal ternary form with nonzero coefficients represents zero
nontrivially, since the two sets of a scaled square and a translated
scaled square have sizes greater than half the field and must meet.
Split off hyperbolic planes, starting with any prescribed isotropic
basis by pairing its first vector with a dual isotropic vector and
projecting the others to the complement. The determinant condition
ensures the last binary form is split as well.

## A unimodular lattice with seven distinguished vectors

Fix such an extension $C$. Consider the integral pairs

$$
\mathcal M=\{(b,z)\in\mathbb Z^{511}\times\mathbb Z^7:
 H^Tb=Qz,\ \pi b\bmod p\in C\}.
$$

Put $\sigma(z)=\mathbf1^Tz$ and use the positive definite form

$$
\begin{aligned}
\langle(b,z),(b',z')\rangle
 &= (\pi b)^T\pi b'/p+z^Tz'/m\\
 &= \big(b^Tb'-z^Tz'-119\sigma(z)\sigma(z')\big)/p.
\end{aligned} \tag{2}
$$

The first line has denominators prime to $p$ after cancellation at
$p$ by isotropy. The second has only $p$ in the denominator. This
proves integrality.

The kernel of the map to $z$ is the scaled lattice $L_C$ of determinant
$m^7$. To verify this directly, the unscaled blockwise zero-sum lattice
has determinant $m^7$, the congruence restriction costs index
$p^{252}$ and the form is divided by $p$ in dimension 504.
Every $z$ occurs. Choose integral $b$ with the prescribed block sums,
then adjust it by an integral blockwise zero-sum vector to kill
$\pi b$ modulo $p$. This is possible since within-group differences
span the zero-sum space also over the field. The orthogonal projection
to the remaining seven dimensions therefore has Gram $I_7/m$ on its
projected basis. Multiplying the two determinants gives one.

Write

$$
g_j=(Hq_j,m e_j),\qquad g=\sum_j g_j=(247\mathbf1,m\mathbf1).
$$

The $g_j$ are orthogonal of squared length $m$, and
$\langle g_j,(b,z)\rangle=z_j$. The vector $g$ is characteristic,
meaning $\langle g,x\rangle\equiv\langle x,x\rangle\bmod2$ for all
$x\in\mathcal M$. Indeed $\mathbf1^Tb=247\sigma(z)$ and reduction
of the second line of (2) modulo two gives $\sigma(z)$.

Each allowed column gives a unit vector $(b,e_j)$. Conversely any unit
vector with $z=e_j$ has $\sum b_i^2=247=\sum b_i$ by (2), so it is
such a column.

## Why seven missing columns are harmless

An integral unit vector splits off orthogonally over the integers by
subtracting its integral scalar projection. The given columns split
off mutually orthogonal unit vectors. The complement $N$ is positive
definite integral unimodular of rank $h$, the number of missing columns.

We use [Elkies' characterization of the standard lattice](https://arxiv.org/abs/math/9906019).
A nonstandard positive definite integral unimodular lattice of rank $h$
has a characteristic vector of squared length at most $h-8$.
Thus for $h\le7$ the complement is standard, and for $h=8$ it is
standard exactly when odd. In rank eight the only possible shorter
characteristic vector is zero, which is characteristic precisely
in an even lattice.

Whenever $N$ is standard, extend the given units to an orthonormal
integral basis $u_1,\ldots,u_{511}$. By characteristic parity the
seven integers $\langle g_j,u_i\rangle$ have odd sum for each $i$.
Yet

$$
\sum_{i,j}\langle g_j,u_i\rangle^2=\sum_j\|g_j\|^2=511.
$$

Each of the 511 terms in the outer sum must therefore equal one.
After signs, every basis vector has $z=e_j$ for some $j$. The
multiplicity of each $j$ is $\|g_j\|^2=m$. This completes the array
inside the same $C$ and proves the count assertion.

For $h=8$ the projection of $g$ into $N$ is $g_0=(d,r)$.
It is characteristic there. Thus $N$ is even exactly when
$g_0/2\in N$ by unimodularity. If all entries are even this half is
indeed in $\mathcal M$, because 2 is invertible modulo $p$ and the
remaining defining condition is linear. It is already perpendicular
to the selected units. If any entry is odd it cannot belong to
$\mathcal M$. This proves the positive direction of the parity test.
In the even case the argument holds for **every** extension $C$.
Any putative completion would yield one such $C$ by (1), and the
missing units could not belong to an even complement.

## Why the completion is unique

Let $B,B'$ be the two matrices of $h>0$ new columns, in the same
type order. Write $T$ for the $h\times7$ matrix with rows $e_j^T$
for those types. The full row Gram is prescribed, hence
$BB^T=B'B'^T$. Both matrices have rank $h$. It follows that
$B'=BO$ with $O$ orthogonal. Their sums within types agree since
$AH=HQ$ for either completion, so $OT=T$. From the column Gram,

$$
pO=B^TB'-TT^T-119J_h.
$$

In particular $pO$ is integral. Adjoin an all-ones row to $B$ and
$B'$. The relation is unchanged since $O$ fixes the all-ones vector.
Choose an invertible $h$-row submatrix containing that row. Its
absolute determinant is at most $h^{h/2}/2^{h-1}$ by doubling the
other rows, subtracting the all-ones row and applying Hadamard's
inequality. For $1\le h\le9$ this is less than 127. Cramer's rule
now gives denominators prime to 127 for $O$. Hence $O$ is integral,
and an orthogonal integral matrix fixing $\mathbf1$ is a permutation.

## Finding the row groups from a partial array

If the column types are supplied but the row partition is unknown,
the within-type differences span dimension $t-7$ for $t\ge503$
columns with the required intersections and type counts. Indeed
on coefficients summing to zero in each type the column Gram acts
as $pI$, and each type occurs. All seven row indicators must lie in
the orthogonal complement of these differences, of dimension
$511-t+7$. Up to eight missing columns this is at most 15.
Projection to suitable independent coordinates is injective there,
so there are at most $2^{15}$ binary candidates for individual
indicators. In a proposed partition the block sums immediately give
the table to test. The uniqueness assertion above is for the fixed
partition and table.
