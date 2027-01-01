# Exact Hadamard pairs with vanishing relative distance gap

Write $\omega=e^{2\pi i/3}$, $\delta=\omega-\omega^2$, and let
$\mu_d$ be the $d$th roots of unity. A $\mathrm{BH}(n,d)$ is a
matrix $X$ of order $n$ with entries in $\mu_d$ and $XX^*=nI$.
Distance counts the entries that differ, with the row and column
labels fixed.

**Theorem.** For every $p=9^r$, $r\ge1$, put

$$
m=p(p+3),\qquad \lambda=p^2+\tfrac34.
$$

For some positive integer $h$ divisible by $6$ there are two
$\mathrm{BH}(n,3)$ matrices of order $n=\lambda h^2$ differing
precisely on $m$ squares of side $h$ with disjoint row sets and
disjoint column sets. Every changed entry goes from $1$ to $\omega$.
Thus their distance $t$ satisfies

$$
\frac tn=\frac m\lambda=1+\frac{3p-3/4}{p^2+3/4}>1,
\qquad \lim_{r\to\infty}t/n=1.
$$

Thus the [second distance theorem](second-distance.md) at powers
of three has no order-independent analogue with a fixed factor
greater than one. We start with the compressed equation from
that theorem. The main issue is to realize its entries as block
averages while retaining exact orthogonality on every other mode.

The construction uses large auxiliary dimensions. It gives no small
upper bound on the order needed for a particular distance ratio.
All auxiliary Hadamard matrices used below are constructed explicitly.

## 1. Compression onto the square indicators

Let $P,Q$ have as columns the normalized indicator vectors of the $m$
chosen row sets and column sets respectively, each of size $h$. Call
rows or columns in their unions *active*. We will construct $X$ with

$$
 XQ=hPB,\qquad X^*P=hQB^*. \tag{1}
$$

Here $B$ is an $m$ by $m$ matrix such that

$$
 B_{ii}=1,\qquad BB^*=B'B'^*=\lambda I,\qquad
 B'=B+(\omega-1)I.
$$

For $X$ ternary, the first equation of (1) says in particular that
each row of the $i$th diagonal square has average $1$. So each entry
of that square is $1$. In bases starting with $P$ and $Q$, (1) makes
$X$ a direct sum with first summand $hB$. Consequently

$$
 Y=X+h(\omega-1)PQ^*
$$

is ternary, has the stated distance, and replaces $hB$ by $hB'$ with
no change to the Gram matrix. This proves the theorem once we obtain
$X$.

For the compression, partition $m$ points into $p+3$ groups of size
$p$. Partition these groups into quartets, possible since
$p\equiv1\pmod4$. Identify each group with $\mathbb F_3^{2r}$,
using the orthonormal basis of its additive characters divided by
$\sqrt p$. Each group has $p-1$ groups outside its quartet. Assign
its nontrivial characters bijectively to those groups. Define a
Hermitian involution $S$ as follows.

* For groups in different quartets, exchange their two basis vectors
  assigned to one another.
* In the four constant directions of each quartet, use $J_4/2-I_4$,
  where $J_4$ is the all-ones matrix.

Indeed these are disjoint summands, and $(J_4/2-I_4)^2=I_4$.
In the original point coordinates $2pS$ has entries $-1$ within a
group, $1$ between distinct groups of a quartet, and entries in
$2\mu_3$ between quartets. The last assertion follows because each
such ordered group pair has precisely one rank-one term given by
two normalized characters. Put

$$
 C=\tfrac12I+pS,\qquad B=I+\omega^2 C,\qquad B'=\omega I+\omega^2 C.
$$

Then $C=C^*$, $C^2-C=(p^2-1/4)I$, and both Gram matrices equal
$I-C+C^2=\lambda I$. The diagonal of $B$ is $1$. Its off-diagonal
entries lie in $\mu_3$ between quartets. The other unordered pairs
$e=\{i,j\}$ have $B_{ij}=B_{ji}$ of one of two types,

$$
 -\omega^2/2\quad\text{within one group (minus)},\qquad
 +\omega^2/2\quad\text{between groups in one quartet (plus)}.
$$

## 2. A ternary array with a simple spectral defect

Use a fiber $G=\mathbb F_2^a\times\mathbb F_3^b$ of size
$h_0=2^a3^b$ at each point. Assign a
different nontrivial binary character $s_e$ to each minus or plus
pair incident with the same point, and a different nontrivial
ternary character $t_e$ to each incident plus pair. This only
requires $h_0=O(p^2)$. Greedily colour the edges of each quartet
of groups, a complete graph of order $4p$. Fewer than $8p-2$
colours can be forbidden at each step by already coloured
neighbours. Choose $2^a$ and $3^b$ minimally above $8p$ and
associate distinct nontrivial characters of each type to the
colours. Extend the characters to $G$ by ignoring the other factor. All characters on $G$ are products of
binary and ternary characters.

Construct a square array $A$ of order $m h_0$. For $|B_{ij}|=1$,
its $(i,j)$ block is constant $B_{ij}$. For either orientation of
a remaining pair $e$ and fiber coordinates $x,y$, write
$\sigma=s_e(x)\overline{s_e(y)}$, and for a plus pair also set
$\tau=t_e(x)\overline{t_e(y)}$. Use entries

$$
 A_{ix,jy}=
 \begin{cases}
 \omega^2(-1+\delta\sigma)/2 &\text{minus},\\
 \omega^2\big[(1+\sigma)+(1-\sigma)\tau\big]/2 &\text{plus}.
 \end{cases}
$$

They belong to $\mu_3$ by $\sigma=\pm1$ and
$(-1\pm\delta)/2\in\{\omega,\omega^2\}$.

In normalized character bases the matrix $A/h_0$ has summand $B$
on the fiber constants. At the two endpoints of a pair it exchanges
the indicated modes with the following coefficients, equal for
both orientations.

| Pair | Character | Coefficient |
| --- | --- | --- |
| minus | $s_e$ | $\omega^2\delta/2$ |
| plus | $s_e$ | $\omega^2/2$ |
| plus | $t_e$ | $\omega^2/2$ |
| plus | $s_et_e$ | $-\omega^2/2$ |

Indeed the kernel $\chi(x)\overline{\chi(y)}/h_0$ is the orthogonal
projection onto the character $\chi$. The exchanges are disjoint by
the choice of characters. All other modes have coefficient zero.
In particular $A$ is normal. With $k=h_0^2\lambda$, the residual
$(kI-AA^*)/h_0^2$ is diagonal in this basis, with values

$$
 0\ \text{on constants},\qquad
 p^2\ \text{on minus modes},\qquad
 p^2+\tfrac12\ \text{on plus modes},\qquad
 p^2+\tfrac34\ \text{on unused modes}. \tag{2}
$$

## 3. A sparse completion by commuting squares

We decompose the diagonal array (2) as a sum of squares of functions
$b_1,\ldots,b_d$ on the coordinates $(i,\chi)$. Each function will
agree at the two ends of any exchange and vanish on constants.
At a fixed point $i$ it will have one of three forms,

* zero everywhere,
* value $1$ at a single character and zero elsewhere,
* value $1/2$ at each of two distinct characters with the same
  ternary component and zero elsewhere.

In the following construction each new label means a fresh function
supported just on the indicated coordinates.

1. For each exchange use $p^2$ labels of value $1$ on the two
   exchanged coordinates. For each unused nonconstant coordinate
   use $p^2$ labels of value $1$ there alone. This fills the minus
   modes and leaves residuals $1/2$ and $3/4$ on plus and unused
   modes respectively.
2. For each plus pair $e$, use two labels of value $1/2$ on both
   $t_e$ and $s_et_e$ at both endpoints.
3. To handle the plus characters $s_e$, consider any three groups
   of a quartet. Partition the edges between those three groups into
   triangles. In arbitrary numberings by $\mathbb Z/p\mathbb Z$,
   take all triples $(x,y,x+y)$, which cover each of the three
   kinds of edges exactly once. Do this for every triple of groups
   in each quartet. Each plus edge occurs twice, once for each
   possible third group. Give each triangle one label of value
   $1/2$ at both ends of each of its three edges, on the respective
   characters $s_e$. At each vertex this selects exactly two binary
   characters. Each plus coordinate now has its required two labels
   of value $1/2$.
4. At a point $i$ and for each fixed ternary component, pair up
   all unused characters. This is possible because for the trivial
   component the number remaining is
   $2^a-1-((p-1)+3p)=2^a-4p$, and for each nontrivial component
   the $2^a$ characters have lost modes only in pairs $t_e,s_et_e$.
   Give each unused pair three labels of value $1/2$.

This gives exactly (2) since each half contributes $1/4$ to the
sum of squares. Define $P_j$ to be diagonal with entries $h_0 b_j$
in the fiber character basis. The $P_j$ are Hermitian, commute with
one another and with $A,A^*$, and satisfy

$$
 \sum_{j=1}^d P_j^2=kI-AA^*.
$$

In physical coordinates they have entries in $\{0\}\cup\mu_6$.
Indeed a full label at one point gives a character kernel
$\chi(x)\overline{\chi(y)}$. Two half labels within one function
give the average of two such kernels with common ternary factor,
so the average is either zero or a sixth root.

On the cube $\mathbb F_2^d$ define real symmetric signed permutation
matrices $L_j$ by

$$
 L_j e_x=(-1)^{\sum_{u<j}x_u}e_{x+\epsilon_j},
$$

where $\epsilon_j$ is the $j$th unit vector of the cube. They have
disjoint supports and square to the identity. For $j<l$, flipping
coordinate $j$ changes the sign in $L_l$, whereas flipping $l$ does
not change the sign in $L_j$. Thus they pairwise anticommute. Put

$$
 A_0=I_{2^d}\otimes A,\qquad R=\sum_j L_j\otimes P_j.
$$

Then $R=R^*$ commutes with $A_0,A_0^*$ and has entries in
$\{0\}\cup\mu_6$ by disjointness. Anticommutation and commutation of
the two respective tensor factors give

$$
 R^2=I_{2^d}\otimes\sum_j P_j^2=kI-A_0 A_0^*.
$$

It follows by normality of $A_0$ that

$$
 W=\begin{pmatrix} A_0&R\\ -R&A_0^*\end{pmatrix},
 \qquad WW^*=kI_s,\qquad s=2^{d+1}m h_0.
$$

Thus $W$ is a square array with exactly $k$ sixth roots in each row
and column, and zeros elsewhere.

Choose the $m$ active fibers on each side in the copy of $A$ at
the origin of the cube in the upper left block. Their normalized
indicators $P^{(0)},Q^{(0)}$ satisfy

$$
 WQ^{(0)}=h_0P^{(0)} B,\qquad
 W^*P^{(0)}=h_0Q^{(0)} B^*.
$$

This follows from the constant summand of $A/h_0$ and the vanishing
of every $P_j$ on constants. The entire active row by active column
subarray equals $A$, hence has ternary entries and no zeros.

## 4. Filling all zeros by copies of the support

Number the rows and columns of $W$ by $\mathbb Z_s$, using
$\mathbb Z_a$ for the integers modulo $a$. Colour its columns so
that columns with intersecting supports have different colours.
Greedy colouring uses at most $q=k(k-1)+1$ colours by regularity.
Write $\gamma(j)$ for the colour of $j$. We can label each row $u$
by a vector $c(u)\in\mathbb Z_k^q$ so that $c_{\gamma(j)}(u)$
is a bijection onto $\mathbb Z_k$ on the support of every column
$j$. Indeed at any fixed colour these supports are disjoint.
Let $\iota_b:\mathbb Z_k^{q-1}\to\mathbb Z_k^q$ insert zero at $b$.

Partition the pairs of a left and a right set of size
$\ell_0=s k^q$ into copies of the support of $W$. Both point sets
are $\mathbb Z_s\times\mathbb Z_k^q$. For each
$(t,x,z)\in\mathbb Z_s\times\mathbb Z_k^q\times\mathbb Z_k^{q-1}$
place a copy by the injections

$$
 u\longmapsto (u+t,x+c(u)),\qquad
 j\longmapsto (j,x+\iota_{\gamma(j)}(z)).
$$

The pair $(i,a),(j,b)$ belongs to exactly one supported edge.
Indeed for $d=\gamma(j)$ the equation $c_d(u)=a_d-b_d$ selects
one supported row $u$ in column $j$. Then $t=i-u$, $x=a-c(u)$
and $\iota_d(z)=b-x$ are uniquely determined, with $(b-x)_d=0$
as required. Each point occurs in
$r_0=\ell_0/k$ copies, since each incidence accounts for $k$ pairs.

Give each point $r_0$ different tags and use a separate partition
for each pair of tags on the two sides. Now each side has
$\ell=r_0\ell_0$ points and every point occurs in $w=r_0^2$ copies,
so $\ell=kw$.

### A sixth-root Hadamard basis of square order

Here is a direct construction of a $\mathrm{BH}(w,6)$ for every
perfect square $w$. For a prime $l$, on the points of
$\mathbb F_l^2$ let $E_s$ record whether two points lie on the same
line of direction $s$, including equality. For the $l+1$ directions,

$$
 E_s^2=lE_s,\qquad E_sE_t=J\ (s\ne t),\qquad
 \sum_s E_s=lI+J.
$$

The first identity counts all points on a line, the second uses
the unique intersection of nonparallel lines, and the third uses
the unique direction of a distinct pair. Choose $\varepsilon_s$
in $\mu_6$ summing to $1$. For odd $l$ take $-\omega,-\omega^2$
and $(l-1)/2$ pairs $1,-1$. For $l=2$ take $1,1,-1$. Then
$H=\sum_s\varepsilon_s E_s$ has sixth-root entries, with diagonal
$1$, and

$$
 HH^*=l(lI+J)+(1-(l+1))J=l^2I.
$$

Tensor these matrices over the prime factors of $\sqrt w$ with
multiplicity, using $[1]$ for an empty product. This proves the
required existence without an external existence theorem.

### Local bases at the points

At each left point $i$ take an orthonormal basis
$(f_{i,C})_{C\ni i}$ of $\mathbb C^w$, indexed by the incident
copies. Use the columns of a $\mathrm{BH}(w,6)$ divided by
$\sqrt w$. Likewise use bases $(g_{j,C})_{C\ni j}$ on the right.
Distinguish one copy $C_0$. At all its vertices take the vector
for $C_0$ to be $\mathbf 1/\sqrt w$, possible by multiplying the
individual coordinates of the local basis by sixth roots.

For each pair of points $i,j$ let $C$ be the unique copy supporting
that edge and $u,v$ the corresponding row and column of $W$.
Use the $w$ by $w$ block

$$
 M_{ij}^{\rm block}=w W_{uv}\, f_{i,C} g_{j,C}^*.
$$

All entries belong to $\mu_6$. In the local bases, ordered first by
copy, $M$ is the direct sum of $wW$ over all copies. In fact every
coordinate in these bases is one vertex of one copy, and a pair of
coordinates interacts precisely along a supported edge of that copy.
Thus

$$
 MM^*=kw^2 I,\qquad n_1=\ell w=kw^2=\lambda h_1^2,
 \qquad h_1=h_0 w.
$$

In $C_0$, expand each active row and column of $W$ into its full
set of $w$ coordinates. Each active set now has size $h_1$, and
its normalized indicator represents the original indicator in the
$C_0$ summand by our constant basis vectors. Hence for their
indicator matrices $P^{(1)},Q^{(1)}$,

$$
 MQ^{(1)}=h_1P^{(1)}B,\qquad M^*P^{(1)}=h_1 Q^{(1)}B^*.
$$

Every active row by active column entry of $W$ was nonzero, so
every corresponding block here uses $C_0$. These blocks are
constant with their original ternary values. In particular the
entire active subarray is still ternary.

## 5. Removing signs while preserving both indicator spaces

For any sixth-root Hadamard matrix with a designated ternary
subarray we can remove all signs while preserving the action on
indicator spaces supported there, up to a common scale. We use
one three-dimensional factor per term in a binary decomposition
of the sign matrix. The following four arrays, with indices
$x,z\in\mathbb F_3$, are ternary Hadamard matrices of order three,

$$
 \begin{aligned}
 T_{00}(x,z)&=\omega^{xz-z^2},&
 T_{10}(x,z)&=\omega^{xz-x^2},\\
 T_{01}(x,z)&=\omega^{-xz+z^2-x^2},&
 T_{11}(x,z)&=\omega^{xz}.
 \end{aligned}
$$

Indeed each differs from the Fourier matrix or its conjugate by
row and column phases. Completing the square gives

$$
 (T_{00}T_{10}^*)_{xy}=-\delta\,\omega^{x^2+xy-y^2},\qquad
 (T_{01}T_{11}^*)_{xy}=\delta\,\omega^{x^2+xy-y^2}.
$$

For the first sum the exponent is $-z^2+(x-y)z+y^2$ and for the
second it is $z^2-(x+y)z-x^2$. Use
$\sum_z\omega^{\pm z^2}=1+2\omega^{\pm1}=\pm\delta$.
Consequently the unitaries

$$
 D_{ab}=(-1)^{ab}T_{ab}/\sqrt3,\qquad a,b\in\{0,1\},
$$

satisfy $D_{00}D_{10}^*=D_{01}D_{11}^*$. They factor as
$D_{ab}=U_a V_b^*$ with unitaries
$U_a=D_{a0}$, $V_0=I$, $V_1^*=D_{00}^*D_{01}$.

Put $c=\mathbf1/\sqrt3$ and $e=e_0$. Two normalizations of these
four matrices will be used independently.

* In a row factor, multiply the columns of $T_{ab}$ by ternary
  phases depending only on $b$ and the column index so that both
  $T_{0b}$ have first row all ones. This changes only the $V_b$
  in the factorization. Unitarity gives $D_{0b}c=e$ for both $b$.
  Use $(u,v)=(e,c)$ in this factor.
* In a column factor, multiply the rows of $T_{ab}$ by ternary
  phases depending only on $a$ and the row index so that both
  $T_{a0}$ have first column all ones. This changes only the $U_a$.
  Thus $D_{a0}e=c$ for both $a$. Use $(u,v)=(c,e)$.

Call an entry of $M$ negative if it lies in $-\mu_3$ and write
$\nu(i,j)$ for its indicator. Split this binary matrix into
its inactive rows and its active rows, padding with zeros, and
write each part as a sum of rank-one terms $a(i)b(j)$ over
$\mathbb F_2$. For the first part take row factors, with $a$
zero on active rows. For the second part take column factors,
with $b$ zero on active columns since the active subarray is
ternary. Such decompositions follow by taking a basis of the
column or row space, respectively. In our construction the
binary rank of $\nu$ is at most $2\ell$. Indeed within the block
at points $i_0,j_0$ the sign bit is a function of the local row
plus a function of the local column, by the outer product in
Section 4. The former contributions use at most one outer product
per right point and the latter one per left point.

Pad with zero terms to have $g$ factors of each type, taking
$g$ to be the larger rank of the two parts. Put $D=3^{2g}$ and
form tensor products over all factors in a fixed order,

$$
 \mathcal U_i=\bigotimes U_{a(i)},\qquad
 \mathcal V_j=\bigotimes V_{b(j)},\qquad
 u_*=\bigotimes u,\qquad v_*=\bigotimes v.
$$

For every active row $i$ and active column $j$ the row factors have
$a(i)=0$ and the column factors have $b(j)=0$. Thus
$\mathcal U_i\mathcal V_j^*v_*=u_*$ for every such pair, or
equivalently there is one common unit vector $\eta$ with

$$
 \mathcal U_i^*u_*=\eta\quad(i\text{ active}),\qquad
 \mathcal V_j^*v_*=\eta\quad(j\text{ active}).
$$

Now define

$$
 X=\sqrt D\,\Big(\bigoplus_i\mathcal U_i\Big)
 (M\otimes I_D)\Big(\bigoplus_j\mathcal V_j\Big)^*.
$$

Its $(i,j)$ block is $M_{ij}(-1)^{\nu(i,j)}$ times a tensor product
of ternary $T_{ab}$ matrices in the chosen normalizations. Thus
$X$ is ternary, and $XX^*=n_1D I$ by unitarity.

Both $u_*,v_*$ are normalized indicator vectors on $3^g$ coordinates.
Set $P=P^{(1)}\otimes u_*$ and $Q=Q^{(1)}\otimes v_*$. Their columns
are normalized indicators of disjoint sets, now of size
$h=h_1 3^g$. The common vector identity gives

$$
 \begin{aligned}
 XQ
 &=\sqrt D\,\Big(\bigoplus_i\mathcal U_i\Big)
       \big((M Q^{(1)})\otimes\eta\big)\\
 &=\sqrt D\,h_1(P^{(1)}\otimes u_*)B=hPB.
 \end{aligned}
$$

Applying the same identity to the adjoint gives $X^*P=hQB^*$.
This establishes (1) at order $n=n_1D=\lambda h^2$. The replacement
in Section 1 completes the construction.
