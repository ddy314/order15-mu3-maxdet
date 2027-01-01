# Which partial designs pass every local integrality test?

Use the [Barba parameters and subgroups](completion.md). Keep the points
labeled and fix any $v-h$ blocks of a partial design, with $h\ge1$.
A **rational completion** in this note has the given incidence columns
and satisfies the exact equations

$$
A^TA=dI+\lambda J,\qquad A^T\mathbf1=k\mathbf1.
\tag{1}
$$

Say the partial design passes the local test if for every finite set
of primes there is one such rational completion with denominators
divisible by none of those primes. The completion may depend on the
set. This tests integrality of the Gram factor, without imposing
$A_{ij}^2=A_{ij}$ as extra local equations. Over the integers (1)
itself forces the binary alphabet, since the sum and squared length
of each column are both $k$.

**Theorem.** The local test is equivalent to genuine completion
whenever $h\le8$. This threshold is sharp. At order 25 there are
16 blocks passing the local test to which only one further block
can be added. The obstruction there has a three-congruence certificate.

There is also a criterion for the local test at **any** $h$. Put

$$
a=k\mathbf1-\sum_{\rm given} b,\qquad g=\gcd(h,a_1,\ldots,a_v).
$$

If $g=1$ the local test always passes. In general let $R$ be the span
of the centered given columns in $W=L/dL$. For every prime $\ell\mid g$
one must be able to find $u\in W$ with

$$
u\in R^\perp,\qquad Q(u)=0,\qquad
u^T\overline{a/\ell}\ne0\bmod d, \tag{2}
$$

where the bar means centering and reducing modulo $d$.
These conditions, taken separately, suffice. In particular a prime
dividing $g$ but not $d$ prevents passage of the local test.

## 1. A single marked vector

For an admissible extension $C\supseteq R$ recall the positive
unimodular lattice

$$
M_C=\{(b,t)\in\mathbb Z^v\times\mathbb Z:
  \mathbf1^Tb=kt,\ \bar b\in C\},\qquad
\langle(b,t),(b',t')\rangle=(b^Tb'-\lambda tt')/d .
$$

The given $(b,1)$ are orthogonal units. Split them off, leaving a
unimodular lattice $N$ of rank $h$. The projection of the characteristic
vector $e=(k\mathbf1,v)$ into $N$ is $e_0=(a,h)$. It is characteristic
and has squared length $h$.

**Claim.** With $C$ prescribed, rational completions integral at any
finite set of primes and with centered column span $C$ modulo $d$
exist exactly when $e_0$ is primitive in $N$. Include all primes
dividing $d$ among the prescribed primes.

Indeed (1) is the statement that the vectors $(A_i,1)$ for the
columns $A_i$ form an orthonormal basis over the rationals. Their
sum is $e$ since $e$ pairs to one with each of them. At a prime
of integrality they form a basis of $M_C$ over the local integers
if their residues belong to $C$. This follows by unimodularity.
Conversely a local basis gives the full prescribed span at each
prime of $d$, since $(b,t)\mapsto\bar b$ maps $M_C$ onto $C$
already at $t=0$. Thus the remaining basis must send the vector of
$h$ ones to $e_0$. Primitivity is necessary.

For the converse we construct such bases in Sections 2 and 3.
To remove the prescription of $C$, note first that any rational
completion integral at the primes of $d$ has totally isotropic
centered residues by the calculation in the
[completion proof](completion.md), clearing denominators prime to
$d$. Extend them to an admissible subgroup. There are finitely many
subgroups, so one can fix a single $C$ for all finite sets by taking
increasing sets exhausting the primes and passing to a subsequence.

Now $e_0$ is divisible by $\ell$ in $N$ exactly when $\ell\mid g$
and $\overline{a/\ell}\in C$. The perpendicularity conditions
hold automatically for a scalar multiple of $e_0$. Since
$\ell\,\overline{a/\ell}\in R$, only the $\ell$-primary component
can matter. By self-duality and the isotropic extension argument,
an extension avoiding this element exists exactly when (2) holds.
Project each witness $u$ to its own primary component. These
projections are still isotropic and mutually orthogonal, and retain
their nonzero pairings. Adjoin all of them to $R$ before extending.
This proves the criterion once the claim is proved.

## 2. Local bases

We show that a positive integral unimodular lattice $N$ of rank $h$
with a primitive characteristic vector $e_0$ of squared length $h$
is isometric over every $\mathbb Z_\ell$ to the standard lattice
with its vector of ones, respecting the marked vector.

We record two elementary facts on local forms.

* At odd $\ell$, unimodular forms of the same rank and determinant
  square class are isometric. Over the residue field diagonalize and
  eliminate pairs of nonsquares, using that every nonzero element is
  a sum of two squares by counting the two sets of squares. Lift the
  basis change. If the current Gram matrix $B$ differs from the
  desired $D$ by a multiple of $\ell^j$, the correction
  $I+B^{-1}(D-B)/2$ doubles the precision.
* At two, **even** unimodular forms of the same rank and determinant
  square class are isometric. Split off planes using a pairing that
  is odd. In rank at least four the half-norm has a nonzero zero
  modulo two, since one can use either one plane or the sum of two
  vectors of odd half-norm in orthogonal planes. Lift the zero by
  successive powers of two using a vector pairing oddly with it.
  Pair the primitive isotropic vector with a vector pairing to one
  and subtract a multiple of the first to make the second isotropic.
  This splits a hyperbolic plane. For the final plane a Gram matrix
  $\left(\begin{smallmatrix}2a&b\\ b&2c\end{smallmatrix}\right)$
  has determinant $7\bmod8$ in the split case and $3\bmod8$ in the
  other case. Indeed $b$ is odd and the half-norm has a nonzero
  zero modulo two exactly when $ac$ is even. In the nonsplit case
  lift a vector of half-norm one and choose a partner with pairing
  one. Calling them $e,f$, replace $f$ by $f+t(e-2f)$. The half-norm
  becomes $c+(1-4c)t+(4c-1)t^2$, with $c$ now the half-norm of $f$.
  It can be made one by lifting from $t=0\bmod2$ with odd derivative.

If $h$ is a unit at $\ell$, split off the marked vector on each side.
The complements have matching determinant square classes. At two
they are even by the characteristic condition, so the facts just
proved apply.

If $\ell\mid h$, choose $f$ with $\langle e_0,f\rangle=1$ by
primitivity and unimodularity. At odd $\ell$ one can make $f$
isotropic by first adding $t e_0$, solving
$f^2+2t+ht^2=0$ with unit derivative, then rescaling $f$ to
restore the pairing one. Here $f^2$ denotes squared length.
This gives the same unimodular plane on both sides, and we
match the complements.

At two with $h$ even we want $f^2=1$. Initially $c=f^2$ is odd.
The plane on $e_0,f$ has unit determinant $hc-1$, and its
complement is even. If $h\equiv2\bmod4$, arrange $c\equiv1\bmod4$
first. In positive complement rank one can add a vector of squared
length two modulo four, which exists by the nonsingular polar form
of the half-norm. When $h=2$ the determinant $2c-1$ is a unit
square so this congruence already holds. Now replace $f$ by
$f+t(e_0-hf)$. It still pairs to one and its squared length is

$$
c+2(1-hc)\big(t-(h/2)t^2\big).
$$

Setting this equal to one, after division of the difference by two,
has a solution modulo two by the preparation of $c$ and has odd
derivative. Lift it. The resulting plane matches the one on the
vector of ones and a coordinate vector. The even complements
match as before. This proves the local assertion.

## 3. One rational basis for finitely many primes

First $M_C$ is standard over the rationals. To see this write $B$
for the dot form on the zero-sum space of dimension $v-1$.
We have $B\perp\langle v\rangle\simeq I_v$ and
$M_C\otimes\mathbb Q\simeq (B/d)\perp\langle1/v\rangle$.
Now $4\mid v-1$ and $dI_4\simeq I_4$ by Lagrange's four-square
theorem and quaternion multiplication. Since
$v+4d=(2q+1)^2$, the form $\langle v,d\rangle$ represents one
and so is isometric to $\langle1,vd\rangle$. Consequently

$$
dB\perp\langle dv,1\rangle
\simeq dI_v\perp\langle1\rangle
\simeq I_v\perp\langle d\rangle
\simeq B\perp\langle v,d\rangle
\simeq B\perp\langle1,vd\rangle.
$$

Cancel the common lines by reflection in the difference of
equal-length vectors whenever they differ. Thus $dB\simeq B$,
and $B/d\simeq dB$ by rescaling. This gives the asserted rational
isometry. Reflections can then align the specified orthogonal units
successively, followed by the vector of length squared $h$ in the
complement. Thus we have a rational isometry on the marked complement.

For each selected prime compare this isometry with the local one of
Section 2. The difference on the source is an orthogonal map fixing
the vector of ones. On its perpendicular space choose determinant
$+1$ by precomposing locally with a transposition of the new positions
when necessary. For $h=1$ the marked map is already unique.

An orthogonal map of determinant $+1$ is a product of an even number
of reflections. Indeed for a nonisotropic vector at least one of its
sum and difference with its image is nonisotropic, so one or two
reflections align the vector and induction applies on its perpendicular.
Pad the local lists with equal pairs to equal lengths. In a rational
basis of the perpendicular space approximate the reflecting vectors
simultaneously at the selected primes, by clearing denominators and
applying the Chinese remainder theorem. Reflections depend continuously
on these vectors where the squared lengths are nonzero. At sufficient
precision the resulting rational map still sends the standard basis
to a local integral basis at each selected prime. This completes the
claim without moving the prescribed blocks.

## 4. The sharp boundary

An actual completion passes the local test. Conversely for $h\le7$
there is always a completion by the [completion theorem](completion.md).
For $h=8$ a primitive $e_0$ excludes an even complement, since in
an even unimodular lattice every characteristic vector is twice
a lattice vector. Thus the rank-eight argument there completes
the design. At $h=9$ the following obstruction is already possible.

Take $q=3$, so $(v,k,\lambda)=(25,9,3)$. Each row below prints
one incidence **column** $b_i$, numbered from one.

```
1100100100100001100001001
1100010010001001010100010
1100001001010100010010001
1010100010010100001001010
1010010001100010100010010
1010001100001001001010100
1001100001001010001100001
1001010100010100100100100
1001001010100010010001100
0100001001000000101101110
0101100000111000000010110
0110000010001110100000101
0000011100011010000001011
0000100101000111010000110
0000101010010011100110000
0000000111111000111000000
```

The displayed columns give $B^TB=6I_{16}+3J_{16}$ and no two
points occur together more than three times. Point three has
deficit five, so $\gcd(9,5)=1$ gives the local test.

Let $z$ indicate positions 2 through 10 and put
$w=(9\mathbf1-\sum b_i-z)/2$. Direct addition gives
$B^Tz=3\mathbf1$ and the following three short checks.

$$
\begin{aligned}
z &\equiv b_4+b_8+b_{10} &&\pmod2,\\
z &\equiv b_1-b_2+b_3-b_4-b_5+b_7 &&\pmod3,\\
w &\equiv b_3+b_4+b_{10}+b_{12}+b_{14}+b_{15} &&\pmod2 .
\end{aligned}
$$

Here $w$ is integral by the displayed entries.
If another block $b$ can be added, the first two congruences
give $b^Tz\equiv3\bmod6$. It is either nine, forcing $b=z$,
or three. In the latter case

$$
2b^Tw=9\cdot9-16\cdot3-3=30,
$$

so $b^Tw$ is odd, contrary to the third congruence. Hence $z$ is
the only available block. The example passes every finite set
of local integrality tests with all 16 columns fixed and admits
no genuine completion.
