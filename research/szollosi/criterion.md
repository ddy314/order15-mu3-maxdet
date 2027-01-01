# Completing two-circulant cores at order 134

Use the [Fourier convention and core](README.md) of the construction.

## Why a line matters at order 134

Here are two restrictions on arbitrary borders. Only the core $M$ is
assumed to have the two-block form above. No shape is imposed on the
border beyond the sixth-root alphabet.

**Four rows.** Let $m>2$ be odd. For a completion with four extra rows
and columns, necessarily $3\mid m$, and there are exactly two exceptional
cubic characters. Their energy sums are 4, all others have sum $2m+4$.
Consequently a four-row border with $m=65$ cannot give order 134.

**Eight rows.** Take $m=63$ and $G=\mathbb F_3^2\times C_7$.
Every completion with eight extra rows and columns has exactly four
exceptional characters. They belong to the dual plane of $\mathbb F_3^2$.
If no three lie on a line, then at each of the four characters both
individual energies have to be 4.

*Proof.* For border width $w$ write the completed matrix as
$\left(\begin{smallmatrix}K&U^*\\ V&M\end{smallmatrix}\right)$.
Put $n=2m+w$ and $d_\chi=n-|\widehat x(\chi)|^2-|\widehat y(\chi)|^2$.
Both $VV^*$ and $UU^*$ act by $d_\chi I_2$ on the character pair.
Thus $0\le d_\chi\le n$ and their rank bound gives at most $w/2$
positive deficits. The trace gives $\sum_\chi d_\chi=m w$.
In the two cases $mw>(w/2-1)n$, so exactly $w/2$ deficits are positive.
Both halves of each column of $U,V$ are flat vectors supported in
Fourier space on these exceptional characters.

For width four this already forces each half to be a scalar multiple
of just one character. Indeed, the squared modulus of a sum of two
distinct character terms has a nonzero coefficient at their quotient
when both terms are nonzero, since the quotient has odd order greater
than one. A single character proportional to a sixth-root vector takes
sixth-root values, hence cubic values by odd order. Every exceptional
character occurs, so there are at least two cubic characters and
$3\mid m$. In each half, $d_\chi$ is $m$ times the number of columns
using $\chi$. Since $m$ is odd, the only possible smaller case
$m=3$ deserves attention. There $d_\chi$ is either 3, 6 or 9.
For $m\ge5$ we have $n<3m$, so the two counts must both be two.

For $m=3$, a count of one in either half would mean a character is
used by just one column in that half. Its nonzero contribution to the
cross block of $VV^*$ could not cancel, contrary to that block being
zero. This also proves both counts are two, giving energy 4.

For width eight, no character involving $C_7$ is exceptional.
The six automorphisms of the 21st cyclotomic field fixing $\omega$
and acting on the seventh roots preserve the set of positive deficits,
since a zero deficit is an algebraic equality fixed by each automorphism.
A nontrivial seventh-root component would therefore require six slots.

Suppose now that no three of the four points are collinear. They form
a parallelogram. To see this, send three points to $0,e_1,e_2$ by an
affine change of coordinates. The fourth can only be $e_1+e_2$,
$e_1-e_2$ or $-e_1+e_2$. Each diagonal has a difference that occurs
only once as an ordered difference in the four-point set. The
corresponding coefficient of the squared modulus of a flat vector
vanishes, so a half-column cannot use both endpoints of either diagonal.
This leaves at most two terms. The odd-order argument above reduces
this to one.

Each character is again used exactly twice in each half since
$n=134<3m$. In particular $UU^*=VV^*=2mP$ and the lower left Gram
equation gives $K^*=-V^*MU/(2m)$. Each column of $U$ must use distinct
characters in its two halves. Otherwise at most four of the eight
columns of $V$ could give a nonzero entry in that column of $K^*$.
The same holds with $U,V$ exchanged.

For a given column of $U$, the two characters it uses occur altogether
eight times in $V$. Every column of $V$ must meet this pair at least
once. Thus each meets it exactly once. The corresponding entry of
$K^*$ is a phase times a single entry of $A_\chi$ divided by 2.
As each character is used in both halves of both borders, every entry
of every exceptional $A_\chi$ must have modulus 2. This proves the
second restriction.

## A complete criterion for the eight-row border

For the same $G=\mathbb F_3^2\times C_7$, the following are **all**
possibilities for a core $M$ that admits a sixth-root completion of
width eight. The ordinary energy sums must be 134. On the four exceptional
characters one of the following holds.

1. The four individual energy pairs are all $(4,4)$.
2. Three characters lie on a line, with energy pairs $(1,7),(4,4),(7,1)$
   in some order. The fourth point has $(4,4)$.

Conversely either pattern suffices. The proof below does not assume
a pairing or a character form for the border. The same criterion holds
on any finite abelian group of order $m\ge63$ provided the four
exceptional characters are cubic, with 134 replaced by $2m+8$.
In dimensions above two, four affinely independent points have all
ordered nonzero differences distinct, so the preceding argument for
a set containing no line applies there too.

### Flat vectors supported on a line and one point

It remains to prove necessity when the exceptional set is
$L\cup\{\rho\}$, where $L=\eta\langle\lambda\rangle$ is a line of
order three and $\rho\notin L$. Each difference from $\rho$ to the
line occurs only once. Thus each upper or lower half of a border
column is either a phase times $\rho$ or has the form

$$
g\longmapsto\eta(g) f(u(g)),\qquad
\lambda(g)=\omega^{u(g)},\qquad f:\mathbb F_3\to\mu_6.
$$

Consequently $d_\rho$ is a multiple of $m$ and each $d_\chi$ on $L$
is a multiple of $m/9$, since the Fourier coefficients of $f$ in the
character basis are third parts of Eisenstein integers. The sum of
the four deficits is $8m$ and each is at most $2m+8$. Hence
$d_\rho\ge2m-24>m$ and $d_\rho=2m$.
For $m>72$, $m/9>8$ forces the remaining deficits to be at most $2m$.
For $63\le m\le72$, the presence of four cubic characters implies
$9\mid m$. At $m=63,72$ each deficit is also divisible by three,
because all cubic-character values are 1 modulo $1-\omega$, so their
energy sums are congruent modulo three. Thus the next possible value
above $2m$ is at least $2m+3m/9>2m+8$. In all cases every deficit
equals $2m$.

### The forced border bases

It follows that $U^*U=V^*V=2mI$ and $W=-K^*=V^*MU/(2m)$,
with the notation of the previous proof. In each border the point
$\rho$ occurs twice in each half. A column cannot use it in both
halves, since it would meet at most four columns of the other border.
Thus four columns use the point once and four have both halves on $L$.

Consider the two columns of $U$ with the point in the lower half.
Their upper halves must agree up to a phase. Indeed their inner
product has modulus $m$ by cancellation with the lower halves.
Call the common upper line vector $\eta f$. Every column with both
halves on the line must have upper half orthogonal to $\eta f$.
Three unit complex numbers summing to zero are, up to a common
phase, $1,\omega,\omega^2$ in some order. Every permutation of
$\mathbb F_3$ is affine. Thus these upper halves are phase multiples
of $\eta f\lambda$ or $\eta f\lambda^2$.

Apply the same argument in the other half and in $V$. On either
side we now have eight orthogonal basis columns of length $\sqrt m$,
four for each copy, consisting of the point and three line vectors
$\eta f\lambda^j$ with $j=0,1,2$. Allow a different $f$ in each
copy on each side. Call $j=0$ the distinguished line slot.
Each slot occurs twice by the Gram identity, and the columns using
one slot must share their other slot as well, by orthogonality.
Thus the border has exactly the pair structure used in the construction,
up to phases. Each pair of point and line slots uses a distinguished
line slot.

Write $B_U,B_V$ for the two ordered bases and $U=B_U D_U$, $V=B_V D_V$.
The matrices $D_U,D_V$ are direct sums, up to permutations, of
two-by-two sixth-root Hadamard matrices. Put

$$
T=B_V^* M B_U/m,\qquad
W=D_V^*T D_U/2,\qquad T=D_V W D_U^*/2 .
$$

Every two-by-two submatrix of $T$ selected by a row pair and a column
pair has squared Frobenius norm 4. This follows from the first formula
for $W$ by unitary invariance on those pairs. In particular every
entry of $T$ has squared modulus at most 4. Each row of $A_\rho$
has squared norm 8, so its entries have squared modulus 4.
The submatrices just considered that contain one entry of $A_\rho$
therefore have all other entries zero. In particular, **every one of
the four three-by-three line blocks has a zero at its distinguished
row and column**.

All entries of $T$ are Eisenstein integers. The last formula for $T$
puts them in $\tfrac12\mathbb Z[\omega]$. Each line block in physical
coordinates $u=0,1,2$ is integral before the basis changes, since its
entries are sums of sixth roots over fibres of $u$. Changing to the
two bases of three flat vectors puts its entries in
$\tfrac13\mathbb Z[\omega]$. The denominators are coprime.

### Restricting the three line energies

Use the normalization modulo 3 from the construction, without the
conjugate reflections. The translations and phases preserve
completability, as verified below. Write the three line coefficients
of $x$ as $a_j=2+3r_j$. The coefficients $b_j$ of $y$ have the same
residue. Since their norms sum to 8 at each point, the only possible
individual norms are 1, 4 and 7. In particular the $a_j$ lie in

$$
\{-1,\,2,\,2-3z,\,-1+3z\}.
$$

Put $c=\sum_j r_j\bmod(1-\omega)$ in $\mathbb F_3$.
For the entries of norm 1, 4 and 7 respectively the contributions
are $-1,0,1$. The analogous sum for $y$ is therefore $-c$.

Suppose $c\ne0$. Write $F=(\omega^{uj})_{u,j=0}^2$.
In physical coordinates on the line the upper left block is

$$
A=F\operatorname{diag}(a_j)F^*/3
=2I+F\operatorname{diag}(r_j)F^*
\equiv 2I+cJ\pmod{1-\omega},
$$

where $J$ is all ones. This reduction is invertible because $J^2=0$
over $\mathbb F_3$. The other three blocks have the same form up
to sign and replacing $c$ by $-c$.

For input and output phase vectors $f,h$ let $D_f,D_h$ be their
diagonal matrices. The corresponding block of $T$ is
$T_0=F^*D_h^* A D_f F/3$. As $T_0$ is integral,
$D_h^* A D_f F=F T_0$ shows that $Af$ is proportional to $h$
modulo $1-\omega$, with nonzero factor. If the three signs of
$f\bmod(1-\omega)$ are not constant, their sum is nonzero and
$2f+cJf$ has a zero coordinate. This is impossible. Thus $f$ and
$h$ have constant sign modulo $1-\omega$ in every block.

Up to a phase each of the four vectors is now cubic-root valued.
Its exponent on $\mathbb F_3$ is a polynomial of degree at most two.
An affine polynomial gives a single Fourier mode. A genuine quadratic
gives all three modes with coefficients of modulus $1/\sqrt3$ and
ratios in $\mu_3$, by the same square completion as before. A single
mode on one side cannot meet a quadratic on the other, since the
distinguished entry must vanish and every $a_j,b_j$ is nonzero.
Thus either all four vectors give single modes or all four are quadratic.

Single modes give the character case already proved, contradicting
$c\ne0$. In the quadratic case the distinguished zero of the upper
left block gives $\sum_j a_j w_j=0$ with $w_j\in\mu_3$.
Reduction modulo 3 shows $\sum w_j\equiv0\bmod3$. The three
weights are therefore all equal or all distinct. Distinct weights
sum to zero exactly, giving $\sum r_j w_j=0$ and hence $c=0$.
The equal case forces $\sum a_j=0$. The same argument forces
$\sum b_j=0$. This is impossible since $\operatorname{Re}(a_j+b_j)$
is either 4 or $-1/2$ and three such numbers cannot sum to zero.
We have proved $c=0$.

Thus either all three energies of $x$ are equal or the three are
$1,4,7$ in some order. To exclude constant 1 or 7, one of the
three-by-three line blocks of $T$ would have Gram matrix $7I$.
Its distinguished column has a zero and its other two entries must
have norms 3 and 4, since every entry has norm at most 4. Call these
entries $u,v$. They are coprime because $v\bar v-u\bar u=1$.
Any other column has its corresponding two entries equal to
$t(-\bar v,\bar u)$ for an Eisenstein integer $t$, by orthogonality.
If $t=0$ its third entry would have norm 7, impossible. Otherwise
these two entries already cost at least 7. Every column would vanish
in the same row, contrary to invertibility. This proves necessity.

### Sufficiency for the given core

For the all-4 case take the four exceptional characters as four slots
in each copy. Identify these characters with the elements of
$\mathbb F_2^2$ in any order. Pair top $j$ with bottom $j+(1,0)$ in
$U$, and top $j$ with bottom $j+(0,1)$ in $V$, using both signs in
each pair. Every column of $U$ meets each column of $V$ in one
character. The entries of $W$ are therefore half an Eisenstein
integer of norm 4, up to sign, hence sixth roots. The Gram calculation
above gives the completion. This is Schumer's construction.

For the unequal case, order the three characters as in the theorem.
Every ordering of a three-point line is affine. We must check that
the normalization used earlier permits completion of the original
core as well.

For translations $x'(g)=a\,x(g-s)$, $y'(g)=b\,y(g-t)$ with
$a,b\in\mu_6$, the new core is obtained from the old by evaluating
its row indices at offsets $0,-s-t$ and its column indices at
offsets $-s,-t$ in the two halves, and by scaling the row halves by
$1,\overline{ab}$ and the column halves by $a,b$. All these changes
extend to the whole matrix. Thus we may normalize modulo 3.

There are two norm-7 coefficients, one on each side. If both are
$2-3z$ use the [first corner](README.md). If both are its conjugate,
simultaneously reflect and conjugate both words, which amounts to
negating all group indices and conjugating the matrix. If the two
coefficients differ, the same simultaneous operation lets us take
$a_2=2-3z$ and $b_0=-1+3z$.

For this last case use the following replacement table in the same
construction.

| Border | Basis | Pairs in order | Exponents |
|---|---|---|---|
| $U$ | $B(0,0)$ | $(0,5),(2,1),(3,7),(4,6)$ | $0,0,2,0$ |
| $V$ | $B(1,2)$ | $(0,5),(2,1),(3,6),(4,7)$ | $0,0,0,-1$ |

Using the [formula for $L$](README.md) with input shifts $(0,0)$ and
output shifts $(1,2)$ gives the rows of $W$ as

```
00035404
00032131
00304023
33034023
52004100
03112544
03445541
25004430
```

The same Gram identity applies, completing the proof.

The criterion leaves the construction of the words at order 134 open.
In the group $\mathbb F_3^2\times C_7$ it reduces **all** eight-row
completions of the stated core to two explicit types of Fourier data.
It imposes no restriction on matrices lacking such a core.
