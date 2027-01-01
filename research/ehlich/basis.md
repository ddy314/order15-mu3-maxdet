# A balanced square of order 252

Here is a construction with **one free square on each side**
and a binary corner. It covers every solution at 511, after
permutations within groups. All three squares have order 252.
The last test is entrywise, with no Gram equations left to check.
We also give a version in which one chooses actual columns first.

Use the [incidence convention](completion.md) with $m=73$,
$p=127$, seven groups, indicator matrix $H$, and any valid
table $Q$. All formulas for residues are over $\mathbb F_p$.
Write

$$
\pi=I-HH^T/m,\qquad W=\ker H^T,\qquad D=HQH^T/m .
$$

Here $D$ has constant entries $Q_{ij}/73$ on each block.

## 1. The construction

Split the 73 positions of every group as $36+36+1$.
Order all first parts together, all second parts together,
then the seven final positions. Write $I$ for the first 252
indices in this ordering, on each side. Put

$$
S=I_7\otimes\mathbf1_{36}^T,\qquad L=S^TS.
$$

Choose **independently** two matrices $M,N$ of order 252,
each satisfying the same equation, shown here for $M$,

$$
(M+L/37)^T(I_{252}+L)(M+L/37)
     =-(I_{252}+L/37). \tag{1}
$$

Write

$$
G(M)=\begin{pmatrix} I_{252}\\ M\\ -S(I_{252}+M)\end{pmatrix}.
$$

Choose a binary square $B$ of order 252. Put $X=B-D_{I,I}$
and form

$$
\boxed{A=D+G(M)XG(N)^T\pmod {127}.} \tag{2}
$$

**Theorem.** If all entries of (2) are 0 or 1, their binary
representatives give a solution at 511. Every solution is obtained
this way up to permutations within the groups. One can require
$X$ to be invertible. In choosing the 36 first positions on
either side of a full solution one may exclude any one position
in each group, independently on the two sides.

### Explicit parameters for both squares

In (1) the only free parameter is an ordinary orthogonal matrix
$O$ over $\mathbb F_{127}$. Indeed put

$$
R(a)=I_{252}+(a-1)L/36,\qquad
T=I_{126}\otimes
\begin{pmatrix}19&20\\-20&19\end{pmatrix}.
$$

Then every choice is given exactly once by

$$
M=R(1/52)\,O\,T\,R(33/52)-L/37,\qquad O^TO=I_{252}. \tag{3}
$$

For $L^2=36L$ gives $R(a)R(b)=R(ab)$, and modulo 127
we have $52^2=37$, $33^2=73$, $19^2+20^2=-1$.
Thus $R(52)^2=I_{252}+L$, $R(33/52)^2=I_{252}+L/37$
and $T^TT=-I_{252}$. Substitution proves (1), and solving
for $O$ gives the converse. Use an independent $O$ for $N$.

### Why just the alphabet test suffices

We have $H^TG(M)=0$ and

$$
G(M)^TG(M)=I_{252}+M^TM+(I_{252}+M)^TL(I_{252}+M).
$$

Completing the square gives exactly (1) for vanishing of this
expression. Thus each $G$ spans a self-dual space inside $W$,
which has dimension 504. If (2) is binary then $AH=HQ$ and
$A^TH=HQ^T$ hold first modulo 127 and hence exactly, since
each block sum lies between 0 and 73.

The projected columns are in the span of $G(M)$. By
[automatic compatibility](completion.md), columns of different
types meet in 119 and those of the same type in 120 unless
identical. Even repetitions are impossible. For one column
of type $j$ let $a$ be its multiplicity among the 73.
Its total intersection with those 73 is

$$
73\cdot120+127a= q_j^T q_j = 200+73\cdot119 ,
\qquad q_j=Qe_j,
$$

using $AH=HQ$. Hence $a=1$. This proves sufficiency.

## 2. Choosing 36 positions in each group

For necessity let $A$ be a full solution. On $W$ the maps
$A,A^T$ have rank 252, with

$$
C=AW=\ker(A^T|_W),\qquad
C'=A^TW=\ker(A|_W).
$$

Indeed both images are totally isotropic. On the integral
blockwise zero-sum lattice $\Lambda$ we have
$A^TA=AA^T=pI$, so $p\Lambda\subseteq A\Lambda$ and
$[\Lambda:A\Lambda]=p^{252}$. The same holds for $A^T$.

A coordinate set for a subspace is called an information set
if restriction to those coordinates is an isomorphism. We show
that **any** self-dual subspace $C\subset W$ has an information
set of 36 positions per group. Let $W_J$ be the part of $W$
supported on a union $J$ of groups. It is nondegenerate
of dimension $72|J|$. The projection of $C$ onto $W_J$ has
perpendicular there equal to $C\cap W_J$, which is isotropic.
Consequently the coordinate functionals of the groups in $J$
have rank at least $36|J|$ on $C$. Removing one coordinate
in each group does not reduce their span, since they sum to zero.

For completeness, the independent representatives argument
is short. Make 36 copies of the set of available functionals
in each group. In any subcollection the union has rank at
least the number of sets by the preceding bound. Under this
condition independent representatives exist. Induct on the
number of sets. If a proper nonempty subcollection is tight,
first choose its representatives and then work modulo their
span, where the rank condition follows by adjoining that
subcollection. Otherwise choose any nonzero member of one set,
discard the set and pass to the quotient by that vector.
Every remaining nonempty subcollection had a unit of slack.
The one-set case is immediate.

Use such information sets for $C$ and $C'$ independently.
After reordering, a generator with first 252 rows the identity
has exactly the form $G(M)$ or $G(N)$ by the group sums.
Since $A-D=\pi A=A\pi$ has these column and row spaces, it
equals $G(M)(A-D)_{I,I}G(N)^T$. Its rank proves invertibility
of the middle factor. Taking $B=A_{I,I}$ proves necessity.

## 3. No proper union of groups can be tight

For either space of a full solution the rank bound above is
**strict** for every nonempty proper $J$. We prove it for $C'$.
If equality held, projection $E_J$ onto the groups in $J$
would preserve $C'$, since the image has the same dimension
as the subspace $C'\cap W_J$ that it contains.

Over the reals on the blockwise zero-sum space consider

$$
P=A E_J A^T/p .
$$

This is an orthogonal projection, since $A/\sqrt p$ is an
isometry there. It carries $\Lambda$ into itself. Indeed
$A^T\Lambda$ reduces into $C'$, then $E_J$ preserves $C'$,
and $A$ kills it modulo $p$.

Every difference of two coordinates within a single group has
squared length two. Its two orthogonal parts under $P,I-P$
belong to the even lattice $\Lambda$, so one part is zero.
In a group the differences from one fixed coordinate have
pairwise dot product one, so they must all go to the same
part. Thus the image of $P$ consists of whole row groups of
contrasts. At least one group is omitted. But in such a group,
for every column group in $J$, the corresponding block of $A$
kills all differences between columns. Its rows are constant,
contrary to the block sums $0<Q_{ij}<73$. This proves strictness.
Transposing treats $C$.

In particular one can replace the seven quotas of 36 by
**37 in one group, 35 in any other, 36 elsewhere**.
The independent representatives proof still works. With the
original quotas one may even insist on including one specified
available coordinate. Its functional is nonzero by self-duality,
since its projection into $W$ has squared length $72/73$.
Choose it first and pass to the quotient. Subcollections not
using its group had slack, and the quota of its group has
dropped by one.

## 4. A construction starting with actual columns

An equivalent criterion uses only one chosen side. Give
**36 columns of each type** with the prescribed block sums
and intersections, such that the 252 projected columns are
independent modulo 127. Now seek 252 further distinct columns
individually, testing each against just the original columns.
Existence of these two lists is necessary and sufficient.
If the first list has a completion, the completion is unique
up to column order.

Indeed Section 2 applied to $C'$ selects the first list from
any full solution. Conversely its projected span is self-dual.
Each new column passing the individual tests belongs after
projection to that same span. Thus all solutions are mutually
compatible. With 504 columns the [seven-column theorem](completion.md)
completes them. There are either at most 251 or exactly 259
additional individual solutions.

To construct an individual solution, take an information set
for the first list's projected span as in Section 2. Write the
generator with identity on these positions as $G(M)$. For a
type $j$, let $d_j=Hq_j/73$. Choose only a binary word $b$ on
the 252 positions. The remaining **259 entries** are forced by

$$
d_j+G(M)(b-(d_j)_I)\pmod {127}.
$$

Keep it if the residues are binary and it is new. Its block sums
are then correct as integers, so the span condition proves every
intersection. This version needs no choice of $N$ in (2).
