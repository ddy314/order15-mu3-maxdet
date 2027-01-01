# Involutions fixing almost half the rows

Write $E=\mathbb Z[z]$, $z=e^{\pi i/3}$, $\omega=z^2$ and
$\tau=\omega-\bar\omega$. Call a matrix flat if its entries are in
$\mu_6$. Put

$$
n=8q+6,\qquad s=2q+2,\qquad r=4q+2,\qquad
F=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\quad
J=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

Consider invariance under simultaneously swapping $s$ disjoint
pairs of rows and $s$ disjoint pairs of columns, fixing the rest.
Any nonidentity permutation involution of this kind fixes at most
$r$ rows. We study equality in this bound. At order 134 this means
**66 fixed rows and 34 pairs**.

**Theorem.** Suppose there is a symmetric matrix $K$ of order $q+1$
with zero diagonal, flat off the diagonal and $KK^*=qI$. This holds
for $q=1$ and for every prime power $q\equiv1\bmod3$, including 16.
A $BH(n,6)$ with the specified involution exists if and only if
there is a square matrix

$$
L=\begin{pmatrix} A&\sqrt2\,T\\ \sqrt2\,C&D\end{pmatrix},
\qquad LL^*=nI, \tag{1}
$$

where $A$ is a direct sum of $q+1$ blocks, each $F$ or $J$, and
$T,C,D$ are flat of sizes $s\times r,r\times s,r\times r$.
Every choice in (1) gives a construction. The necessity holds
without $K$.

In the all-$F$ case, one can instead choose just $T,D$ with

$$
TT^*=rI,\qquad D^*D=nI-2T^*T,\qquad
A T D^*/2\text{ flat}. \tag{2}
$$

At 134, after choosing $T$, all remaining rows can also be sought
as words of length 66 using two spaces of dimension 32 under
the rank hypothesis in Section 3. The [example](pairs.md) constructs
74 orthogonal rows and shows why its particular choice of $T$
cannot reach 134.

## 1. What the involution forces

Order the swapped positions first. The array has the shape

$$
H=\begin{pmatrix}X&Y&T\\Y&X&T\\C&C&D\end{pmatrix}.
$$

Taking normalized sums and differences of the paired coordinates
on both sides splits it into $L$ and $B=X-Y$, with $A=X+Y$.
This is the same decomposition used in
[Petrescu arrays](https://www.etd.ceu.edu/2012/szollosi_ferenc.pdf#page=100).
Here the sizes and the restrictions on the small blocks come from
maximizing the number of fixed positions.

Indeed, for an arbitrary positive number $s'$ of swaps,
$BB^*=nI$ gives $n\le4s'$ since differences have modulus at most
two. Hence $s'\ge s$. The row and column permutations necessarily
have the same number of swaps since $H$ intertwines them and is
invertible.

At equality $s'=s$, every row and column of $A$ has squared
length $4s-n=2$. A sum of two units has norm $0,1,3$ or $4$.
Thus there are exactly two nonzeros in each row and column, both
units. Since $A\equiv B\bmod2$, two rows cannot meet in just one
nonzero position. Consequently the support splits into full
two-by-two squares.

On each square $B$ equals $\tau$ times a flat block, and off the
squares its entries are twice units. For two rows in one square,
the contribution to $BB^*$ from outside that square is in $4E$.
Inside it is three times a sum of two units. This sum belongs to
$4E$ and has modulus at most two, so is zero. The block of
$B/\tau$ is therefore equivalent to $F$ by row and column phases.
The corresponding block of $A$ differs from it by independent
signs. In particular its cross ratio is $1$ or $-1$. Multiplying
both members of a swapped pair by the same phase normalizes each
block of $A$ to $J$ or $F$. Both possibilities must be retained
in the reduction.

## 2. Constructing the difference block independently

For $q=1$ take $K$ to be the swap matrix. In the prime power
case take a nontrivial cubic multiplicative character $\chi$ of
$\mathbb F_q$, extended by zero. Use $\chi(x-y)$ on the finite
indices and add an index at infinity with ones against every
finite index and zero on the diagonal. This is symmetric because
$\chi(-1)=1$. Two distinct finite rows have inner product $-1$
before adding infinity, since the ratio $(x-t)/(y-t)$ runs over
the field except 1 for $t\ne y$. Each finite character sum is
zero, proving the assertion about $K$.

Replace each entry $k$ of $K$ by
$\left(\begin{smallmatrix}0&k\\\bar k&0\end{smallmatrix}\right)$
to form $P$. Then $P=P^*$ and $P^2=qI$. Set

$$
B=(\tau I+2P)(I_{q+1}\otimes F),\qquad
X=(A+B)/2,\qquad Y=(A-B)/2.
$$

We have $BB^*=2(3+4q)I=nI$. Outside the diagonal blocks $B$
is twice a unit entrywise. Inside them each entry of $A$ is a
sign and each entry of $B$ is $\pm\tau$. Thus $X$ and $Y$ are
flat for *every* allowed choice of $A$. Now (1) gives $HH^*=nI$.

This also works for the first $2s$ rows alone when
$AA^*+2TT^*=nI$. Any additional orthogonal row has the form
$(c^*,c^*,d^*)$ since $B$ is invertible. Its sole linear condition is

$$
Ac+Td=0. \tag{3}
$$

In particular all completions of those rows automatically have
the involution.

For all $F$ we have $A=A^*$ and $A^2=2I$. Thus $TT^*=rI$ and
$C^*=-ATD^*/2$ are necessary. Conversely under (2),
$D^*D T^*=2T^*$, so $C^*C=rI$ and
$A^*T+C^*D=0$. This gives $L^*L=nI$.

**A complete example.** For $q=1$ take $R$ to consist of the
two nonconstant rows of the Fourier matrix of order three. Write
$J_3$ for the all-ones matrix. Use

$$
A=I_2\otimes F,\quad T=R\otimes F,\quad
C=-R^*\otimes F,\quad D=(I_3+\omega J_3)\otimes F.
$$

Indeed $RR^*=3I$, $R^*R=3I-J_3$, $RJ_3=0$ and
$(I_3+\omega J_3)^*(I_3+\omega J_3)=I_3+2J_3$.
This verifies (2) and gives order 14.

## 3. Simultaneous choices at order 134

Fix $A=I_{17}\otimes F$ and a flat $34\times66$ matrix $T$
with $TT^*=66I$. For a flat column $d$ of length 66 keep it
only if $c=-ATd/2$ is flat. The inner product between two new
columns $(c,c,d)^T$ in block notation is

$$
d^*M d',\qquad M=I+T^*T.
$$

We describe two independent choices of subspace which make the
retained lines mutually orthogonal. Every completion arises this way.

* **At 2.** Work over $\mathbb F_4=E/2E$. Let $U$ be spanned by
  the sums of corresponding pairs of columns of $T^*$.
  It is totally isotropic by $TT^*=66I$, and $ATd=0\bmod2$
  puts $d$ in $U^\perp$. Choose a maximal totally isotropic
  subspace of $U^\perp/U$ and require the image of $d$ to lie in it.
  The dimension of the quotient is $66-2\dim U$, hence 32 when
  the 17 sums are independent. For two retained columns
  $d^*Md'=2c^*c'+d^*d'$ vanishes modulo 2.

* **At 67.** Use the two reductions $z\mapsto30,38$, denoted by
  $+,-$. Since $TT^*=-I$ here, $M_\pm$ are projections onto
  $\ker T_\pm$, both of dimension 32, and $M_-^T=M_+$.
  The ordinary pairing between their images is perfect. Choose
  any subspace of $\ker T_+$ and require $M_+d_+$ to belong to it.
  Require $M_-d_-$ to belong to its annihilator in $\ker T_-$.
  Then $d^*Md'$ vanishes in both reductions.

Consequently the inner product belongs to $134E$. It has modulus
at most 134, so distinct retained lines are orthogonal. Conversely
the lines of any completion satisfy both orthogonality conditions.
At 2 extend their image span to a maximal totally isotropic
subspace, and at 67 take the span of the positive projections.

It suffices for one choice to give **64 lines** up to unit
scaling. Together with the 68 initial rows these give 132 rows.
The [two-column theorem](completion.md) applied to the adjoint
finishes the matrix, and (3) keeps the involution. Alternatively
63 lines suffice if the resulting 131 pass the ternary test.
