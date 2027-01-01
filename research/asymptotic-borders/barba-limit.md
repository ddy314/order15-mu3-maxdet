# The exact asymptotic upper limit at orders one modulo three

Let $E=\mathbb Z[\omega]$, $\omega=e^{2\pi i/3}$,
$\delta=\omega-\omega^2$, so $\delta^2=-3$.
A ternary matrix has entries in $\mu_3=\{1,\omega,\omega^2\}$.
Write $D_3(n)$ for the maximum determinant modulus of such
a matrix of order $n$. A ternary Hadamard matrix of order
$b$ has Gram $bI$.

**Theorem.** One has
$$
 \limsup_{\substack{n\to\infty\\ n\equiv1\bmod3}}
        \frac{D_3(n)}{n^{n/2}}=\sqrt{2/e}.
$$
For some $\kappa>0$ this ratio is $\sqrt{2/e}+O(n^{-\kappa})$
along a sequence of orders with consecutive ratios tending to
one. Section 6 also gives a short interval version. We do not
prove convergence along the entire residue class.

The upper bound follows from the ternary Barba inequality
$|\det Y|^2\le (2n-1)(n-1)^{n-1}$, as in
[Munemasa and Núñez Ponasso, §4](https://arxiv.org/pdf/2611.27591).
For completeness, each off-diagonal Gram entry is a nonzero
Eisenstein integer, by reduction modulo $\delta$. Thus the
eigenvalues have sum $n^2$ and sum of squares at least
$n^3+n(n-1)$, the first two power sums of the list
$2n-1,n-1,\ldots,n-1$. If the largest is at least $2n-1$,
apply arithmetic-geometric mean to the others and use that
$x((n^2-x)/(n-1))^{n-1}$ decreases for $x\ge n$. Otherwise,
assuming the matrix is nonsingular and $n>1$, interpolate
$\log x$ quadratically at $n-1$ with its first derivative
there, and at $2n-1$ with its value there. The quadratic
coefficient is negative by concavity. The error of interpolation
has the sign of $(x-(n-1))^2(x-(2n-1))$ since the third
derivative is positive. Summing the resulting majorant proves
the same upper bound.

**How the construction works.** A single eigenvalue twice the
usual size is needed. We build it into a small integral matrix
and arrange that the missing directions can be supplied by
a border. The main obstacle is the diagonal correction needed
to make all entries third roots. Although these blocks are a
vanishing fraction of the entries, their contribution to the
normalized squared Gram error can stay bounded away from zero.
We decompose the correction additively. At each scale we choose
a different basis in which the new cross term vanishes on
nearly all directions. The previous error survives on a single
space with its relative size unchanged.

The [finite input](barba-seed.md) consists of a matrix $Z$
over $E$ at order $c=54$ and ternary matrices $U,V$ of size
$c\times h$ with $h=13\equiv1\bmod3$ satisfying
$$
\begin{aligned}
 U^*U=V^*V&=cI_h,& U^*\mathbf1=V^*\mathbf1&=0,\\
 3ZZ^*&=cI+J-UU^*,& 3Z^*Z&=cI+J-VV^* .
\end{aligned}                                                   \tag{1}
$$
Here $J$ consists of ones. The rows are split into halves
with the following three properties.

* The sum of every row of $Z$ is divisible by $\delta$.
* The sum in each half of every column is divisible by $\delta$.
* The grand total in each row half is divisible by 3.

The proof uses only these properties and (1). In particular it
requires no ternary Hadamard matrix agreeing with prescribed
entries on the support of $Z$.

## 1. Three matrices in a direction

All intermediate sizes $b$ are $54$ times a square power of
three. Use a fixed split of the rows into two equal halves.
Let $P_z$ multiply the first half by $z$ and the second by
$\bar z$, for $z\in\mu_3$. We call $D,X$ compatible if
$$
             D(P_z X)^*+(P_z X)D^*=0
                    \quad(z\in\mu_3).                       \tag{2}
$$
Equivalently $DX^*$ is skew-Hermitian with both diagonal
half-blocks zero. Indeed use $z=1$ and $z=\omega$.
In particular either matrix may independently be multiplied on
the left by any $P_z$ without spoiling (2).

Use triples $(A,D,X)$ with the following properties.

* $D,X$ are compatible ternary Hadamard matrices.
* $D+A$ is ternary, $A$ is divisible by $\delta$ and for some
  ternary matrices $U_A,V_A$ with the same number of columns,
  $$
      AA^*=bI-U_AU_A^*,\quad A^*A=bI-V_AV_A^*,\quad
      U_A^*U_A=V_A^*V_A=bI.
  $$
  Empty matrices of columns are allowed. In particular $A=0$
  is allowed by taking any ternary Hadamard matrix for each
  null frame.

Call these triples admissible. Their ordinary sums form an
$E$-module because multiplication by a third root preserves
admissibility, and $-1=\omega+\omega^2$. We can simultaneously
permute rows within halves and permute columns freely, and can
apply simultaneous arbitrary ternary row and column phases.

Here is a source of compatible pairs. At order $b=54\cdot 9^l$
take a ternary Hadamard $X=B\otimes F$, with
$F_{ij}=\omega^{ij}$ on $\mathbb F_3$. For $B$ use the order-six
Hadamard times enough copies of $F$ in a tensor product. For
the order-six example the exponent rows are
$$
  000000,\ 001122,\ 010221,\ 012012,\ 022101,\ 021210 .
$$
Every difference of two different exponent rows contains each
digit twice. Split the row triples equally between the halves and match
them across the split. Put $V_{ij}'=\omega^{i^2+ij-j^2}$ and
$Q=V'F^*/3$. Since $V'$ is a row and column rephasing of $F$, the matrix
$Q$ is unitary. Moreover $QF=V'$ and
$$
            (Q^*F)_{ij}=-\omega^{-i^2-(j-i)^2}
$$
by completing the two squares in $FV'^*F$. The sum of
$\omega^{x^2+ax}$ over $x$ is $\delta\omega^{-a^2}$ and
the two sums produce $\delta^2=-3$. On each matched pair
of row triples apply
$$
          W=\begin{pmatrix}0&Q\\-Q^*&0\end{pmatrix}.
$$
Thus $D=WX$, using the same notation for the direct sum, is
ternary Hadamard and compatible with $X$.

## 2. Independent elementary changes

We prove two assertions about the module generated by
admissible triples.

**First coordinate.** If a matrix $Y$ over $E$ has row sums
divisible by $\delta$, then $(\delta Y,0,0)$ belongs to the
module.

Indeed take $D=B\otimes F$ as above, now using $X=WD$
since compatibility is symmetric. Use rows $(i,x)$ and columns
$(j,y)$, with $x,y\in\mathbb F_3$. On the support $x=y$
set $A=\delta\omega D$ and elsewhere put $A=0$.
This gives $AA^*=bI$ by the three disjoint copies of $B$,
and $D+A$ is ternary since $1+\delta\omega=\omega^2$.
On any one chosen row we may instead use
$A=-\delta\omega^2 D$ on the same support, since
$1-\delta\omega^2=\omega$. This multiplies that row of $A$
by a unit of modulus one.
The difference isolates $\delta$ times the supported part of
that row of $D$. Column permutations and phases give any set
of $b/3$ columns with arbitrary ternary entries. Differences
give the elementary differences of two coordinates in the row,
times $\delta$, and by a phase change each individual
coordinate times $\delta^2$ up to a unit. These span the
required rows.

**Second coordinate.** If $Y$ satisfies the three divisibilities
of the finite input, then $(0,\delta Y,0)$ belongs to the module.
More precisely, $\delta Y$ is a finite sum of differences
$$
                     e_j=D_j-D'_j                            \tag{3}
$$
where both $D_j,D'_j$ are ternary Hadamard compatible with
one and the same ternary Hadamard $X_j$, and each
$e_j/\delta$ separately satisfies the three divisibilities.

To prove this, use the original pair $D=WX,X$ of §1. Let
$P$ on one row triple send $i$ to $-i$. It commutes with
$F,V'$ and hence with $Q,Q^*$. On a single matched pair
replace $W$ by $\operatorname{diag}(P,P)W$, which is still
skew-Hermitian and unitary. The resulting $D'$ is just
$D$ with two row swaps, one in each half.
The matrix $Y_0=(D-D')/\delta$ has zero column sums in each
half. Its row sums are zero modulo $\delta$ since the sums of
any two rows of a ternary Hadamard are equal modulo 3.
For the latter fact the differences of their exponent rows
are balanced and $\omega^j\equiv1+j(\omega-1)\bmod 3$.
In particular $Y_0$ has the three divisibilities.

All three divisibilities are preserved by ternary row and
column phases, since the phases are 1 modulo $\delta$ and
the respective sums are 0 modulo $\delta$. For the grand
totals apply the row phases first and then the column phases.
They are also preserved by the allowed permutations.
Consequently all such translates of $Y_0$ belong to the
class allowed in (3). Their $E$-linear combinations become
ordinary sums in (3) by common phase multiplication and
interchange of the two matrices.

The span of these translates contains $3$ times any single
entry. Indeed $Y_0$ has a unit entry in each half, and
taking a double difference with a row and column phase
change isolates it times $(1-\omega)^2$. It also contains
every rectangle
$$
                     (v_i-v_j)(v_k-v_l)^T                   \tag{4}
$$
where the $v_i$ are coordinate vectors and $i,j$ are in the
same half. In either half there is a row of $Y_0$ that
contains both zero and a unit, since the swapped rows are
distinct Hadamard rows. Another row in that half is
identically zero. Hence taking a double difference with row
and column transpositions gives precisely one such rectangle
times a unit. Permuting gives them all. Scaling one row or
one column in (4) and subtracting shows that any
two-coordinate difference in a row, or in a column within
one half, is available times $\delta$.

Finally work in each half separately. Subtract rectangles
to concentrate all entries on a fixed row and a fixed
column. Away from their intersection the remaining entries
are multiples of $\delta$ by the two sum conditions. Move
them to the intersection by the available differences. The
remaining value is a multiple of 3 by the total condition.
This proves the assertion. Notice also that
$I_m\otimes(e_j/\delta)$ satisfies the same divisibilities
with the repeated split, since each block does.

## 3. A plane operation preserving the module

Let $k$ be a power of three. For a direction $s$ in
$\mathbb F_k^2$ let $R_s$ indicate being on the same line
of direction $s$, including equal points. For a list of
triples $C_s$ at size $b$, one per direction, use the
coordinatewise operation
$$
                      \mathcal R(C_s)=\sum_s R_s\otimes C_s .
$$
We repeat the split in every new block, so that the new
phases are $I_{k^2}\otimes P_z$. The operation acts by
$k\sum_s C_s$ on plane constants and by $k C_s$ on a
space of multiplicity $k-1$ for each direction. Indeed
$R_s/k$ are orthogonal projections and $R_sR_t=J$ for
distinct directions. Their images away from the constants
are mutually perpendicular and exhaust the remaining space.
Each plane space has an orthogonal basis of unnormalized
ternary characters, by using the characters of the additive
quotient by the line through the origin.

**Closure.** If all $C_s$ and their sum are admissible, then
$\mathcal R(C_s)$ is admissible. Indeed the diagonal blocks
are the sum and the others are individual terms, so the
alphabet conditions hold. The Gram and compatibility equations
follow on the displayed spaces. For null frames take each
plane character times every corresponding old null column.
The characters have squared norm $k^2$, so the scale is
correct and every column remains ternary.

**Module property.** If the $C_s$ are admissible, then
$\mathcal R(C_s)$ is in the new module, even without any
assumption on their sum. Let $C$ be any fixed admissible
triple and choose $\rho_s\in\mu_3$ summing to 1, possible
since there are $k+1$ directions. Start with
$\mathcal R(\rho_s C)$, which is admissible by closure.
For each $s$ add
$$
                  R_s\otimes(C_s-\rho_s C).
$$
This is a difference of two admissible triples. In the
other $k$ directions use identical cancelling triples
$C,\omega C,\omega^2 C$ in the two constructions, and in
direction $s$ use $C_s$ or $\rho_s C$. The two sums on
constants are admissible, as needed.

## 4. The iteration

Set $A_0=\delta Z$ and choose a compatible pair $D_0,X_0$
of ternary Hadamards as in §1. The initial triple
$(A_0,D_0,X_0)$ is a module element by the first assertion
of §2, adding $(0,D_0,X_0)$. Use the second assertion once
at size $c$ to write
$$
                       -A_0=\sum_{j=1}^r e_j
$$
as in (3). Each term will be inserted at one scale.

At a current size $b=cm$ we maintain a module element
$(A,D,X)$ with three invariants.

1. $A$ has the Gram equations of (1) with the factor 3
   removed, at size $b$ and with a column count congruent
   to 1 modulo three. Both null frames are perpendicular
   to $\mathbf1$.
2. $X$ is ternary Hadamard.
3. Outside the diagonal $c$-blocks, $D+A$ is ternary.
   Each diagonal $c$-block equals
   $D_0+A_0+\sum_{i<j}e_i$ before step $j$.

For the error use the quantity
$$
          \eta=\max_{z\in\mu_3}
           \frac{\|D(P_zX)^*+(P_z X)D^*\|_F}{b}.
$$
It is initially zero. We show that step $j$ can increase
it by arbitrarily little.

Write the current triple as an ordinary sum of $l$ admissible
triples. Since $X$ and its summands are ternary, reduction
modulo $\delta$ gives $l\equiv1\bmod3$. Use these terms in
$l$ exceptional directions of an arbitrarily large plane
of order $k=3^a$. For the remaining directions use copies
of the following three admissible triples.
$$
       (0,P_\beta (H\otimes D_j), P_\beta (H\otimes X_j)),
                           \qquad \beta\in\mu_3 .            \tag{5}
$$
Here $H$ is a **Hermitian** ternary Hadamard of order $m$.
Since $m$ is an even power of three, use
$H_{xy}=\omega^{[x,y]}$ for a nondegenerate alternating
bilinear form on $\mathbb F_3^{2u}$. At $m=1$ use $[1]$.
The list sums to zero. For every ordinary direction the
third matrix $X_s$ also satisfies
$$
        E_j(P_z X_s)^*+(P_z X_s)E_j^*=0,\qquad
                           E_j=I_m\otimes e_j .              \tag{6}
$$
Indeed $e_j$ satisfies (2) with $X_j$ by subtraction,
$P_z P_\beta=P_{z\beta}$, and the two terms have the
same first factor because $H^*=H$.

Form the next triple at size $b'=k^2 b$ by
$$
       (A',D',X')=\mathcal R(C_s)+(0,I_{k^2}\otimes E_j,0).
                                                                  \tag{7}
$$
It belongs to the new module by §3 and the second assertion
of §2, since $I_{k^2}\otimes E_j/\delta$ has the three
divisibilities. On plane constants $A'$ acts by $kA$,
and on other spaces by $kA_s$. Thus the first invariant
holds by the same character construction of null frames as
before. Explicitly, the old frames extend with the trivial
character. On that space the term $J_{b'}$ acts by $k^2J_b$,
and each old outer product in the null frame is multiplied by
$k^2$. On the other spaces $J_{b'}$ vanishes and the null
columns come from the corresponding $A_s$.
All added frames use nonconstant characters and are therefore
orthogonal to $\mathbf1$. The added column count is a multiple
of three. Indeed each $A_s$ has row squared norm $b-h_s$,
where $h_s$ is its number of null columns, and each entry is
divisible by $\delta$, so $3\mid h_s$. The second invariant
follows from the plane decomposition. The third follows
directly from the block entries of (7).

Before the diagonal addition in (7), the skew error lives
on constants only, by admissibility in all directions. It
there equals the old error matrix times $k^2$, so its
relative Frobenius norm is unchanged. The addition contributes
only on constants and in the $l$ exceptional directions by
(6). The terms on these $1+l(k-1)$ copies have Frobenius
norm at most $2k\sqrt b\,\|E_j\|_F$ each, since the
third matrix on each copy is $k$ times a ternary Hadamard.
Consequently
$$
     \eta'\le\eta+
       \frac{2\|E_j\|_F\sqrt{1+l(k-1)}}{k\sqrt b}.            \tag{8}
$$
Choose $k$ after the current representation has been fixed.
There are only $r$ steps, so the final $\eta$ can be made
smaller than any prescribed $\epsilon>0$. We now have
$D+A$ ternary everywhere, since the last diagonal blocks
are $D_0$.

## 5. The final plane and the determinant

Fix the last triple and write $U,V$ for its left and right
null frames, each with $d$ columns. Their Gram identities imply
$A^*U=AV=0$. In addition $A$ has constant row sums and
constant column sums. Indeed the eigenspaces of $AA^*$ and
$A^*A$ for the simple eigenvalue $2b$ are spanned by
$\mathbf1$, so $A$ and $A^*$ preserve this line.

By the [sum lemma](criterion.md) the matrix $A$ is a finite
sum of ternary Hadamards since its entries are divisible by
$\delta$, the row and column congruences hold, and $X$
is a ternary Hadamard at this size. The number of summands
is a multiple of three. For a large prime power
$q\equiv-1\bmod3$ place these in boundedly many directions
of a new affine plane of order $q$. Fill every remaining
direction in triples with $P_z X$ for $z\in\mu_3$, whose sum
is zero. Denote the direction matrices by $T_s$ and the
same-line matrices by $R_s$. With $m=bq^2$, $n=m+d$, form
the matrix
$$
    Y=\begin{pmatrix}
       \sum_s R_s\otimes T_s+I_{q^2}\otimes D
                    &\mathbf1_{q^2}\otimes U\\
       \mathbf1_{q^2}^{T}\otimes V^* &J_d
      \end{pmatrix}.
$$
This is ternary by the last invariant and $n\equiv1\bmod3$.

On the plane constants and border, $Y/\sqrt m$ tends as
$q\to\infty$ to
$$
       \frac1{\sqrt b}\begin{pmatrix}A&U\\V^*&0\end{pmatrix},
$$
whose Gram is $\operatorname{diag}(I_b+J_b/b,I_d)$.
Use this last Gram and the identity elsewhere as a reference
$G_0$. Here $G_0=I+pp^*$ for a unit vector $p$ supported on the
plane constants. On the other spaces the error $R=YY^*/m-G_0$
is
$$
            \frac{DT_s^*+T_sD^*}{bq}+\frac{DD^*}{bq^2},
$$
repeated $q-1$ times per direction. For the first term, the
ordinary directions have Frobenius norm at most $\eta/q$
per copy. The boundedly many other directions contribute
$o(1)$ to the sum of squares. The second term has total
squared Frobenius norm $o(1)$ too. Thus
$$
        \|R\|_{\rm op}=o(1),\qquad
        \limsup_{q\to\infty}\|R\|_F\le\eta .
$$
The trace is exactly $n^2/m-(n+1)=d-1+d^2/m$.
Since $G_0^{-1}-I$ has rank one,
$\operatorname{tr}(G_0^{-1} R)=d-1+o(1)$. Use
$\log(1+t)\ge t-t^2$ for $|t|\le1/2$ on the eigenvalues of
$G_0^{-1/2} R G_0^{-1/2}$, noting $G_0\succeq I$. We obtain
$$
 \liminf_{q\to\infty}
    \log\frac{|\det Y|^2}{n^n}
 \ge \log2+(d-1)-\eta^2-d
 =\log(2/e)-\eta^2 ,
$$
where $n\log(m/n)\to-d$. We first choose the finite
sequence of inner planes for a given $\epsilon$ and only
then take $q$ to infinity, for instance along odd powers of
two. Letting $\epsilon$ tend to zero proves the asserted upper limit.

## 6. A power saving along orders with vanishing relative gaps

In fact the construction gives some constant $\kappa>0$ and
orders $n_i\equiv1\bmod3$, $n_{i+1}/n_i\to1$, with
$$
        D_3(n_i)/n_i^{n_i/2}
          =\sqrt{2/e}\left(1+O(n_i^{-\kappa})\right).
$$
The exponent obtained below is small. We include the details
to make the growth of each list and the order of limits explicit.

After any step at size $b$ the module representation may be
taken to have length $O(b)$, with constants depending only
on the original finite certificate and the fixed decomposition
(3). In fact §3 gives length at most $1+3(k+1)$ for the
plane part of (7). For its diagonal part, each copy of
$e_j$ can be handled in isolation in the larger matrix.
The second-coordinate proof of §2 takes only a bounded
number of terms per copy. Use rows and columns of that
copy for the rectangles and the remaining differences.
The generators for a single rectangle or a single entry
cost boundedly many terms in every dimension. There are
$b/c$ copies at new size $b$, proving the length bound.

Fix a positive integer $t$ and choose at step $j$ the size
$k_j=3^{3^{j-1}t}$. The resulting sizes are
$$
                       b_j=c\,3^{(3^j-1)t}.
$$
Thus $k_j/b_{j-1}=3^t/c$, so all steps are possible for
sufficiently large $t$. The ratio
$\|I_{b_{j-1}/c}\otimes e_j\|_F/\sqrt{b_{j-1}}$
is independent of $t$. By (8), the final error satisfies
$\eta=O(3^{-t/2})$. Put $B=3^r-1$, $b=c3^{Bt}$.

For clarity we justify uniform estimates in the last plane.
The entries of $A$ are bounded by an absolute constant from
the fixed initial matrix and the differences of ternary
entries in each direction. Thus $\|D\|_F=O(b)$.
The last-plane list for $A$ can be taken to have length
$O(b^2)$. Its row and column sums are divisible by three,
since each step multiplies these sums by $k_j$ (we can
assume $r\ge1$). Use rectangles to clear all but the
last row and column, as in the [sum lemma](criterion.md).
Each cleared entry is a bounded multiple of $\delta$.
The remaining entries are multiples of three of total
absolute value $O(b^2)$, by the bounded entries before
clearing. Rectangles times $\delta$ and single entries
times three each require only a bounded number of Hadamard
summands by double differences. This proves the claim.

In the Gram estimate of §5 the exceptional directions now
contribute $O(b^3/q)$ to the squared error since there are
$O(b^2 q)$ copies with first-term norm $O(\sqrt b/q)$.
The second term over all directions contributes
$O(b^2/q^2)$. On constants and border the perturbation of
the matrix before taking its Gram has Frobenius norm
$O(\sqrt b/q)$ since $d\le b$. The reference has bounded
operator norm, so when $q\ge b$ the Gram error on that
subspace has the same bound. Consequently
$$
 \|R\|_F^2=O(3^{-t}+b^3/q),\qquad
 \operatorname{tr}(G_0^{-1} R)=d-1+O(b/q^2+\sqrt b/q).
$$
For the trace estimate the rank-one correction is entirely
on the constants subspace. Also
$n\log(m/n)=-d+O(b/q^2)$. Whenever
$$
           3^{(3B+1)t}\le q\le 3^{(3B+2)t},
$$
the logarithm argument proves an error $O(3^{-t})$.
The Barba upper bound itself differs from its limit by
$O(1/n)$. We may take $\kappa=1/(7B+4)$.

An elementary choice of orders uses only odd powers
$q=2\cdot4^a$ in the displayed interval, with the same inner
construction for each $t$. Given large real $x$, write
$z=\log_3(x/(4c))$. Let $t$ range over the integers in
$$
                \frac{z}{7B+7/2}\le t\le\frac{z}{7B+5/2}.
$$
The interval has length tending to infinity. Take
$a=\lfloor(z-Bt)/\log_3 16\rfloor$. Then $q$ lies in
the required interval for large $x$, with room at both ends.
Since $B/\log_3 16$ is irrational, one of these $t$ gives
fractional part $o(1)$ in that floor, uniformly in the
starting point of the interval. This follows by translating
a fixed finite net of an irrational rotation for each desired
precision. Hence $bq^2/x\to1$, and adding $d\le b$ does
not change the ratio. Applied to the geometric midpoints
of prospective relative gaps this proves that the increasing
list of the constructed orders has consecutive ratio tending
to one.

**Short intervals.** For every $\epsilon>0$ there is some
$\rho>0$ such that for every large $x$ one can take
$$
 x\le n\le x+O_\epsilon(x^{61/80+\epsilon}),\qquad
 n\equiv1\bmod3,\qquad
 \frac{D_3(n)}{n^{n/2}}=\sqrt{2/e}+O_\epsilon(x^{-\rho}).
$$
Here we use the prime estimate in the
[construction at orders 15 modulo 18](dense.md), from
[Alweiss and Luo, Theorem 1.1](https://arxiv.org/pdf/1707.05437#page=4).
Choose $\rho>0$ so small that $(7B+2)\rho<1$ and
$19B\rho/80<\epsilon$. Take $t=\lfloor\rho\log_3 x\rfloor$,
form the inner matrices, and put $y=\sqrt{(x-d)/b}$.
Use a prime $q\equiv2\bmod3$ in $[y,y+O(y^{21/40})]$.
Then $b=O(x^{B\rho})$ and $b^3/q=O(x^{-\rho})$.
The uniform Gram estimates above apply with no upper
restriction on $q$. Finally
$$
 0\le n-x=O(by^{61/40})
            =O\!\left(x^{61/80}b^{19/80}\right).
$$
The possible exponents depend on the number of summands used
in (3). Their positivity is the point of this estimate.
