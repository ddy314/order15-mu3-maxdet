# Lifting a prescribed scaled unitary matrix

Let $\omega=e^{2\pi i/3}$, let $\mu_d$ denote the $d$th roots of
unity, and let $\mathcal T$ be the closed triangle with vertices
$1,\omega,\omega^2$. A $\mathrm{BH}(n,d)$ is a matrix $X$ of
order $n$ with entries in $\mu_d$ and $XX^*=nI$.

**Lifting theorem.** Let $B$ be a square matrix of order $m$,
and $\lambda>0$. The following conditions are equivalent.

1. $BB^*=\lambda I$ and every entry belongs to
   $\mathcal T\cap\mathbb Q(\omega)$.
2. For some positive integer $h$ there is an
   $X\in\mathrm{BH}(n,3)$ of order $n=\lambda h^2$ and there
   are matrices $P,Q$ whose columns are normalized indicators
   of $m$ disjoint sets of size $h$ on the row and column sides
   respectively, with
   $$
     XQ=hPB,\qquad X^*P=hQB^*. \tag{1}
   $$

Indeed (1) makes $hB$ a direct summand in orthonormal bases
starting with $P,Q$. Each designated block has constant row
and column average $B_{ij}$. Necessity follows since these are
averages of third roots. If $|B_{ij}|=1$ the block is constant.
Any replacement of such entries by other third roots preserving
$BB^*$ lifts to a replacement of exactly those blocks preserving
$XX^*$. This gives the [simultaneous distance construction](exact-lift.md).
The [rectangular theorem](rectangular-lift.md) removes the
scaled unitarity hypothesis when prescribing block averages.

For sufficiency we allow intermediate square matrices $W$ with
$WW^*=h_0^2\lambda I$ and the two compression equations (1) with
$W,h_0$ in place of $X,h$. Such steps compose. In a further step
of size $h_1$ realizing $W$, the products of the indicator
matrices are normalized indicators of sets of size $h_0h_1$.
Multiplying the equations proves (1) with that product size.

We remove denominators one prime at a time. The construction
assigns one line of frequencies to each block, leaving the other
frequencies free for completing the Gram. The final step gives a
sparse matrix with sixth-root entries on its support. Sections 4
and 5 fill all zeros and remove signs while preserving both
indicator spaces. The dimensions required can be extremely large.

## 1. Reducing one prime factor

Write $\mathcal A_l=\mathcal T\cap l^{-1}\mathbb Z[\omega]$.
Any $z\in\mathcal A_l$ is an average of $l$ elements of
$\{0\}\cup\mu_3$. Write $lz$ as an integer combination of
the three roots and subtract the least coefficient from all
three. At least one is now zero. The barycentric coefficients
of total $l$ differ from these by a common nonnegative number,
so we can pad the list to length $l$ by zeros.

Suppose first that $\lambda\ge1$. Take a prime $p$ and a positive
integer $M$ such that all entries of $B$ belong to $\mathcal A_{pM}$.
For odd $p$ we may first increase $M$ by powers of two.
We shall construct an intermediate $W$ with all entries in
$\mathcal A_M$ if $M\ge2$. For odd $p$ we only use $M\ge2$.
At $p=2,M=1$ the final sparse matrix will instead have entries
in $\{0\}\cup\mu_6$, with a specified fully ternary subarray.

Take $G=\mathbb F_p^a$ for odd $p$ and
$G=\mathbb F_2^a\times\mathbb F_3^b$ for $p=2$, of size $h_0$.
The dimensions can be as large as needed. At each of the $m$
row and $m$ column points introduce a fiber indexed by $G$.
For each ordered position $e=(i,j)$ of $B$ choose a distinct
one-dimensional subspace $\ell_e$ of the dual of $\mathbb F_p^a$.
Write $x\in\mathbb F_p$ for evaluation of a generator of $\ell_e$
on a group element. Build an array $A$ of order $mh_0$ by setting
its block at $e$ equal to the kernel $f_e(g-g')$, for fiber
coordinates $g,g'$. In normalized character bases the block of
$A/h_0$ has diagonal entries
$$
 \frac1{h_0}\sum_{g\in G} f_e(g)\overline{\chi(g)}.
$$

**Odd primes.** Take $M\ge4(p-2)$. In a list of $pM$ terms
representing $pM B_{ij}$ as above, put $M$ terms aside so that
the rest can be grouped into $M$ packets of $p-1$ identical
terms. To do this first set aside the residual count of each
symbol modulo $p-1$. The total is at most $4(p-2)$ and congruent
to $M$ modulo $p-1$, so whole packets can complete the choice.
Write $c_0$ for the sum set aside and $c_1$ for the sum of the
representatives of the packets. Thus
$$
 c_0+(p-1)c_1=pM B_{ij}.
$$
Take $f_e=c_0/M$ at $x=0$ and $c_1/M$ elsewhere. Its mean is
$B_{ij}$. On each nonzero frequency on $\ell_e$ the coefficient
is $(c_0-c_1)/(pM)$, since a nontrivial character sums to $-1$
off the origin in $\mathbb F_p$. It vanishes elsewhere outside
the constant frequency. Double $M$ and all $c_0,c_1$ together
once, leaving these averages unchanged.

**The prime two.** Divide the $2M$ terms at $e$ into two lists
of length $M$. For $x=0,1$ let $c_x$ be the sum in list $x$
and $z_x$ its number of zeros. Choose a different nontrivial
ternary character $t_e$ on $\mathbb F_3^b$ for each $e$. For
ternary coordinate $y$ put
$$
 f_e(g)=(c_x+z_x t_e(y))/M.
$$
This is an average of $M$ third roots. On the two binary frequencies
$u=0,1$ of $\ell_e$, the coefficients at the trivial ternary
frequency and at $t_e$ respectively are
$$
 \frac{c_0+(-1)^u c_1}{2M},\qquad
 \frac{z_0+(-1)^u z_1}{2M}.
$$
The first coefficient at $u=0$ is $B_{ij}$. All unlisted
coefficients vanish.

Thus $A/h_0$ has a summand $B$ on the fiber constants. Elsewhere
it has at most one nonzero entry per row and per column, since
the lines are disjoint off zero and the $t_e$ are distinct.
We call two nonconstant coordinates coupled by a nonzero entry
a match. Each coefficient has modulus at most one, by averaging.

## 2. Completing the missing squared norms

Put $K=(pM)^2\lambda$, an integer by the row norms of $B$, and
$k=h_0^2\lambda$, which need not yet be integral. In the character
bases the two matrices
$$
 \frac{(pM)^2}{h_0^2}(kI-AA^*),\qquad
 \frac{(pM)^2}{h_0^2}(kI-A^*A)
$$
are diagonal. Their weights are zero on constants, $K$ on unused
nonconstant coordinates and $K-|c|^2$ at both ends of a match
with coefficient $c/(pM)$ in $A/h_0$. These are nonnegative
integers.

We assign to each coordinate as many distinct labels as its
weight, using identical labels at the two ends of a match. Each
label defines diagonal Hermitian matrices $P_j,Q_j$ in the left
and right character bases. The marked frequencies have value
$\pm h_0/(pM)$ and the rest zero. We need coincident values on
matched coordinates and physical entries in $\{0\}\cup\mu_6/M$.

**Odd primes.** At a fixed point on one side group frequencies
by their one-dimensional subspaces, omitting the origin. Each
such line has a common weight, even by the doubling in Section 1.
Pair two different lines, taking the positive sign on all $p-1$
nonzero frequencies of one and the negative sign on all $p-1$
of the other. In physical coordinates this
gives the difference of their two annihilator indicators divided
by $M$. Indeed the sum of the characters on a line gives $p$
times the indicator of its common kernel, and the omitted
constants cancel.

**The prime two.** At each point work separately at each fixed
ternary frequency. Pair distinct binary frequencies with the
positive sign on both. In physical coordinates their two binary
characters are signs, so their average times the common ternary
character divided by $M$ gives exactly the required alphabet.
The total weight to pair is even. Start with $2^a K$ including
the constant frequency when present. The subtractions from each
incident block at the fixed ternary frequency either vanish or sum
to
$$
 |u+v|^2+|u-v|^2=2(|u|^2+|v|^2)
$$
for the relevant $c_0,c_1$ or $z_0,z_1$. At the constant
frequency the subtractions sum to $K$ by the row or column norm of
$B$, leaving weight zero there.

**Making the pairs.** For odd primes count each line once with
its common weight, and for two count each binary frequency once.
Give each matched line or frequency a private unused nonconstant
partner at its point. There are arbitrarily many unused ones by
increasing $a$. Use fresh labels shared between the two ends
of each match, always pairing it locally with its private partner
and using the positive sign at the match. The partner starts with
weight $K$ so can bear the whole cost. The remaining weights in
each local pairing problem sum to an even number. At least two
unused objects retain weight $K$ if $a$ was chosen sufficiently
large. Thus no weight exceeds half the total. Repeatedly decrease
the two largest positive weights by one and give that pair a
fresh local label. This preserves the inequality since a weight
equal to half the previous total is necessarily decreased. No
further label touches a matched coordinate.

The two commuting Hermitian families therefore satisfy
$$
 P_j A=AQ_j,\qquad
 \sum_j P_j^2=kI-AA^*,\qquad
 \sum_j Q_j^2=kI-A^*A. \tag{2}
$$
The first identity holds on matches by the common labels and
on constants by vanishing. The others count the weights.

## 3. A sparse completion

Let $d_0$ be the number of labels. On the cube $\mathbb F_2^{d_0}$ define real symmetric signed permutation
matrices $L_j$ by

$$
 L_j e_x=(-1)^{\sum_{u<j}x_u}e_{x+\epsilon_j},
$$

where $\epsilon_j$ is the $j$th unit vector of the cube. They have
disjoint supports and square to the identity. For $j<l$, flipping
coordinate $j$ changes the sign in $L_l$, whereas flipping $l$ does
not change the sign in $L_j$. Thus they pairwise anticommute. Put

$$
 A_0=I_{2^{d_0}}\otimes A,\qquad
 R=\sum_j L_j\otimes P_j,\qquad R'=\sum_j L_j\otimes Q_j.
$$
Then $R,R'$ are Hermitian with entries in $\{0\}\cup(\mu_6/M)$ by
disjointness. From (2), $R A_0=A_0R'$. The $L_j$ anticommute
while the $P_j$ commute, and likewise the $Q_j$. Thus
$$
 R^2=kI-A_0 A_0^*,\qquad (R')^2=kI-A_0^* A_0.
$$
Consequently
$$
 W=\begin{pmatrix} A_0&R\\ -R'&A_0^*\end{pmatrix},
 \qquad WW^*=kI_s,\qquad s=2^{d_0+1}m h_0.
$$

Designate the $m$ fibers on each side in the copy of $A$ at the
origin of the cube in the upper left block as *active*. Their normalized
indicators $P^{(0)},Q^{(0)}$ satisfy

$$
 WQ^{(0)}=h_0P^{(0)} B,\qquad
 W^*P^{(0)}=h_0Q^{(0)} B^*.
$$

This follows from the constant summand of $A/h_0$ and the vanishing
of every $P_j,Q_j$ on constants.

For $M\ge2$ the entries of $W$ belong to $\mathcal A_M$. Indeed
the entries of $A$ and their conjugates belong to it, and
$\mu_6/M\subset\mathcal T$ since the inscribed disk has radius
$1/2$. We can now apply a further step to $W$ itself. Its new
squared scale $k$ is at least one.

**Termination.** Start with a common denominator for $B$.
For each odd prime factor apply the step for that prime. Enlarging
the remaining denominator by powers of two does not affect the
odd part, which strictly decreases. Then apply the binary step
repeatedly with $M$ half the current denominator. If the initial
denominator was one, simply start at two. We reach $p=2,M=1$.

If initially $0<\lambda<1$, start with one extra binary step.
Take $M\ge2$ with all entries averages of $M$ third roots, using
rational barycentric coordinates. Use two identical lists of
length $M$ with no zeros at each position. There are then no
nonconstant matches, so the only use of $\lambda\ge1$, namely
nonnegativity of the weights at matches, is unnecessary.
Choose $h_0$ large enough that $k\ge1$ and proceed with $W$ as
above.

From now on use the notation of the **last** step, $p=2,M=1$.
All entries of $A$ are third roots. In particular the entire
active subarray is ternary. The matrix $W$ has exactly $k$ sixth
roots in each row and column, and zeros elsewhere. Once this
last compression is realized, all previous ones follow by
composition as described after (1).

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
This establishes (1) at order $n=n_1D=\lambda h^2$.
