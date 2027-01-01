# A rank test on the missing group sums

At 511 start with any [compatible partial array](completion.md)
and its table $Q$. For group $j$, let $r_j$ be the number of
columns still missing and set

$$
a_j=H Q e_j-\sum_{\text{given in group }j} b .
$$

A local test asks for a rational completion with the **exact**
two-sided Gram matrices, line sums and group sums, integral at any
prescribed finite set of primes. The same completion must work
at all primes in that set. No binary constraints are imposed on the
missing entries in this test.

**Rank criterion at 511.** The local test passes if and only if for
every prime $\ell$ dividing a positive $r_j$, the following vectors
are independent over $\mathbb F_\ell$.

$$
\{a_j\bmod\ell:\ r_j>0,\ \ell\mid r_j\}
\quad\text{indexed by the corresponding groups.} \tag{1}
$$

One can prescribe **any** maximal isotropic subspace modulo 127
containing the projected given columns as the image of the
blockwise zero-sum lattice. Thus the rank test with at most seven
vectors works for arbitrarily many missing columns and independently
of the chosen subspace. With at most eight missing it also decides
actual completion, by the [completion proof](completion.md).
For eight missing, an even deficit in every group and every row
gives a dependence at two by summing all the displayed columns.

## 1. The marked lattice

We prove the criterion in a form that also proves Section 4 of the
[arithmetic theorem](arithmetic.md). Use its general parameters
$m,p,d,k,\lambda$ satisfying the two norm equations. Fix any
admissible table $Q$ and any self-dual subgroup $C$ of $L/pL$
on which the half-norm vanishes. Write $\pi=I-HH^T/m$,
$\sigma(z)=\mathbf1^Tz$ and consider

$$
\mathcal M=\{(b,z)\in\mathbb Z^n\times\mathbb Z^7:
   H^Tb=Qz,\quad \pi b\bmod p\in C\}.
$$

The form is

$$
\begin{aligned}
\langle(b,z),(b',z')\rangle
 &= (\pi b)^T\pi b'/p+z^Tz'/m\\
 &= (b^Tb'-z^Tz'-\lambda\sigma(z)\sigma(z'))/p .
\end{aligned}
$$

Here $\gcd(m,p)=1$. The first expression is integral at divisors
of $p$ by isotropy, and the second is integral elsewhere.
Every $z$ occurs, since we can first realize the required group
sums and then add a vector of $L$ to kill the projected residue.
The kernel of projection to $z$ has determinant $m^7$, since
its index in $L$ before scaling is $p^{7(m-1)/2}$ and the form
is divided by $p$. Orthogonal projection to the other summand
gives determinant $m^{-7}$. Thus $\mathcal M$ is unimodular.

The vectors $g_j=(H Q e_j,m e_j)$ are orthogonal, of squared
length $m$, and pair with $(b,z)$ to give $z_j$. Their sum is
characteristic. In fact $m\pi b\in L$ has squared length divisible
by $2p$, so

$$
m^2\langle(b,z),(b,z)\rangle-mz^Tz\equiv0\pmod2 .
$$

Since $m$ is odd, the norm is congruent to $\sigma(z)$ modulo two.
Over the rationals $\mathcal M$ is standard. The rational matrix
$A_0$ from Section 2 of the arithmetic proof gives the isometry
$x\mapsto(A_0x,H^Tx)$ from the standard form.

At 511 split off the orthogonal units $(b,e_j)$ of the given columns,
using the chosen $C$. For the arithmetic theorem with arbitrary $m$
we need only the case with no columns given. Let $N$ be the remaining
unimodular lattice of rank $h=\sum_j r_j$. The projections of the
$g_j$ are now

$$
t_j=(a_j,r_j e_j),\qquad \|t_j\|^2=r_j .
$$

Discard the zero vectors. The remaining vectors are orthogonal and
their sum is characteristic in $N$.

## 2. Why primitivity is the exact condition

A subgroup of a free abelian group is **primitive** if the quotient
has no torsion. We will show that we can complete the given units
to a rational orthonormal basis integral at the prescribed primes,
with the $t_j$ equal to sums of the $r_j$ corresponding new basis
vectors, exactly when their span is primitive in $N$.

This is the required matrix statement. In such a basis the pairings
with $g_j$ give precisely the column types, so the incidence
coordinates of the basis have the required column Gram and group
sums. The rows have the required Gram as well, since the induced
map on $L_\mathbb Q$ is a similitude and $Q$ satisfies both Gram
identities. At primes dividing $p$ always request integrality too.
An integral orthonormal basis is a local basis by unimodularity.
The combinations with coefficients summing to zero in each group
are exactly the kernel of projection to $z$, so their reductions
give the prescribed image $C$.

Conversely at 511 even if the image is unspecified, we may include
127 among the selected primes. The integral local Gram factor
satisfies $127 L\subseteq AL$ over the local integers, since $A^T$
preserves $L$ and $AA^T$ acts by 127 there. Its image modulo 127
is maximal isotropic by the determinant calculation in
[the root proof](roots.md). Projection commutes with $A$,
so its columns give local units for this choice of $C$.
The group sums in a basis are always primitive, since they are
disjoint sums of distinct basis vectors.

For a fixed $C$, primitivity of the $t_j$ is equivalent to linear
independence modulo every prime, by elementary divisors. At 511
the $z$ coordinates remove all groups with $\ell\nmid r_j$ from
a possible dependence. The remaining primes are at most 73.
At these primes the congruence modulo 127 costs no index. Division
of a vector by $\ell$ in $\mathcal M$ thus requires exactly the
divisibility of its displayed coordinates, since $H^Tb=Qz$ is
linear. The summand $N$ is primitive in $\mathcal M$. This gives
(1), independently of $C$. With no columns given, at any of the
arithmetic orders, the $g_j$ are primitive as a family since their
pairing map is onto.

## 3. Local isometry of a primitive family

Here is the general fact we need. In a unimodular lattice $N$ of
rank $h$, suppose the orthogonal vectors $t_i$ have positive
squared lengths $r_i$ summing to $h$, span a primitive sublattice,
and sum to a characteristic vector. Over each $\mathbb Z_\ell$ the
marked lattice is isometric to the standard one with disjoint
indicator vectors of these sizes.

We use two elementary facts about unimodular forms.

* Over the integers at an odd prime the rank and determinant square
  class suffice. Over the residue field diagonalize and pair off
  nonsquares, using that every nonzero element is a sum of two
  squares by counting. Lift the basis change. For current and
  desired Gram matrices $B,D$ agreeing modulo $\ell^s$, the correction
  $I+B^{-1}(D-B)/2$ gives agreement modulo $\ell^{2s}$.
* For **even** unimodular forms at two the rank and determinant
  square class again suffice. Split off planes using an odd pairing.
  In rank at least four the half-norm has a nonzero zero modulo two,
  either in one plane or by adding vectors of odd half-norm from
  two orthogonal planes. Lift it by successive powers of two using a
  vector pairing oddly with it. Pair this primitive isotropic vector
  with a partner pairing to one, then subtract the partner's half-norm
  times the first vector from the partner. This splits a hyperbolic
  plane. For a last plane with Gram matrix
  $\left(\begin{smallmatrix}2a&b\\b&2c\end{smallmatrix}\right)$,
  the determinant modulo eight is seven in the split case and
  three otherwise, according as $ac$ is even or odd. In the latter
  case lift a vector $e$ of half-norm one and choose a partner $f$
  pairing to one. Write $c$ for its half-norm in this new basis.
  Replacing $f$ by $f+t(e-2f)$ keeps the pairing and changes its
  half-norm to $c+(1-4c)t+(4c-1)t^2$, which can be made one by
  lifting from zero modulo two with odd derivative.

First split off all marked lines of unit norm at $\ell$ on both
sides, where unit means invertible. For each remaining $t_i$ we
can choose $f_i$ pairing to one with it and to zero with all other
marks, by primitivity and unimodularity.

At odd $\ell$, make $f_i$ isotropic by adding $s t_i$ and solving
$f_i^2+2s+r_i s^2=0$ by lifting with unit derivative, then rescale
to restore the pairing one. Here $f_i^2$ denotes squared length.
This gives a unimodular plane of the same marked type on both
sides. Split it off and continue. Each remaining family is still
primitive in its perpendicular summand.

At two, all remaining $r_i$ are even and $c=f_i^2$ is odd since the
sum of the remaining marks is characteristic. We want a partner
of norm one. Replacing $f_i$ by $f_i+s(t_i-r_i f_i)$ preserves
**all** its pairings with the marks and gives squared length

$$
c+2(1-r_i c)\big(s-(r_i/2)s^2\big). \tag{2}
$$

Process the multiples of four first. Setting (2) equal to one
after subtracting one and dividing by two has a solution modulo
two and odd derivative. Lift it and split off the marked plane.

For $r_i\equiv2\bmod4$ we first need $c\equiv1\bmod4$. If there
is another remaining mark $t_j$, add $t_j-r_j f_j$ when needed.
It is perpendicular to all marks, has squared length two modulo
four, and pairs evenly with $f_i$. Hence it changes $c$ by two
modulo four. At the last mark the complement of $t_i,f_i$ is even.
If nonzero, it contains a vector of squared length two modulo four
by nonsingularity of the polar form of the half-norm. Use it for
the same adjustment. If this complement has rank zero, the
determinant $r_i c-1$ has the square class of $r_i-1$ in the
standard model, forcing $c\equiv1\bmod4$.

We can now solve (2) as before. The split planes match the planes
on an indicator and a coordinate vector in its group in the
standard lattice. Any unmarked complements have matching determinant
square classes, and are even at two by the characteristic condition.
The local facts above finish the proof.

## 4. From finitely many local bases to one rational basis

Start with the rational isometry of Section 1. Align the given
units and then the marks with the prescribed vectors by reflections,
successively in perpendicular spaces. This is possible since the
lengths match and the rational form is positive definite.

Compare with the local maps of Section 3. The changes on the
standard source fix every given coordinate and every group sum.
On the remaining perpendicular space take determinant $+1$ by
precomposing locally with a transposition of two new positions
in the same group if needed. Such a pair exists unless the space
has dimension zero, when the map is already unique.

Each change is a product of an even number of reflections there.
Indeed for a nonisotropic vector at least one of its sum and
difference with its image is nonisotropic, so one or two reflections
align the vector, followed by induction on its perpendicular.
Pad the lists by equal pairs to the same length. Approximate their
reflecting vectors simultaneously in a rational basis, by clearing
denominators and applying the Chinese remainder theorem. Reflections
depend continuously on their vectors where squared lengths are
nonzero. At sufficient precision the single rational isometry
obtained this way still gives a basis integral at all the selected
primes. This proves the criterion and the assertion used in the
[arithmetic theorem](arithmetic.md).
