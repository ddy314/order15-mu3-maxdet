# The first energy levels and the second determinant

Assume $3\mid n$ and $n\ge10^4$. Write
$\mu_3=\{1,\omega,\omega^2\}$ and let $H$ be a matrix of order $n$
over this alphabet. Its energy is $Q=\|HH^*-nI\|_F^2/2$. A matrix
is mixed if the exponent sums modulo three are nonconstant on
the rows or on the columns. It is pure otherwise.

**Theorem.** The following assertions hold whether or not a
ternary Hadamard matrix exists at the given order.

1. For a mixed matrix,
   $$
    Q<15n/2-9\sqrt n-3
    \quad\Longleftrightarrow\quad
    H\text{ is one or two entry changes from a }BH(n,3).
    \tag{1}
   $$
   The possible energies in this range are
   $3(n-1)$ and $6(n-2)+c$, with $c\in\{0,3,9,12\}$.
   All occur whenever a $BH(n,3)$ exists.
2. A pure matrix with positive energy has $Q\ge9n/2$.
   If $Q<6n-18\sqrt{2n}$ and $Q>0$, both Gram perturbations
   divided by three consist of isolated vertices and complete
   bipartite components. After third-root scalings all edges
   have a common value $\epsilon\in\{1,-1\}$ on the two sides,
   and the product of the part sizes is the same for **every**
   component. Equality $Q=9n/2$ occurs precisely when both
   supports are perfect matchings with those unit weights.

**Second determinant theorem.** For every multiple $n$ of three
admitting a ternary Hadamard matrix, including the small orders,
the second largest **distinct** determinant modulus is
$$
 n^{n/2}\sqrt{1-3(n-1)/n^2}.
 \tag{2}
$$
For $n\ge6$ its entire equality class is obtained by changing a single entry
of a ternary Hadamard matrix. The statement does not require a
classification of those matrices.

## 1. Recovering exact rows in the mixed case

In the [degree proof](degree-bound.md), suppose the strict energy
inequality in (1) holds. The assumption of nonexistence in that
proof served to rule out a set of $n-2$ mutually orthogonal rows
or columns. Thus here we obtain just such a set. To make the
implication explicit, suppose neither set existed. The ordinary
classes have size at least $n-2$, so both ordinary supports are
nonempty. Sections 2 and 3 of that proof apply unchanged, since
in the last leaf argument $w=0$ would give $n-1$ mutually
orthogonal columns. This gives the same contradiction.

By adjunction take $n-2$ orthogonal rows. Use the
[completion lemma](two-exceptions.md) to supply the missing two
ternary rows $u,v$. Hadamard orthogonality implies that $v/u$
takes each of the values $1,\omega,\omega^2$ exactly $n/3$ times,
where the division is entrywise.

Let $x,y$ be the two actual remaining rows. Project each onto
the span of $u,v$, giving $x_0,y_0$. Using the other $n-2$
normalized rows as an orthonormal basis of the orthogonal
complement gives
$$
 \|x-x_0\|^2+\|y-y_0\|^2\le Q/n<15/2. \tag{3}
$$
The entries of $x_0/u$ are constant on the three classes of
$v/u$, say $a+b\omega^i$ for $i=0,1,2$. Each constant lies
within $\tau=\sqrt{45/(2n)}<1/20$ of a third root $\zeta_i$
by (3). But $\sum_i\omega^i(a+b\omega^i)=0$, so
$|\sum_i\omega^i\zeta_i|\le3\tau<1$. This Eisenstein integer
must vanish. Thus the three $\omega^i\zeta_i$ are all distinct.
Since a permutation of three residues has the form $i\mapsto c\pm i$,
the values $\zeta_i$ are constant or constant multiples of $\omega^i$.
This rounds the row to a third-root multiple of $u$ or $v$.
Round $y$ in exactly the same way.

Each disagreement of an actual entry with its rounded root costs
at least $(\sqrt3-\tau)^2>5/2$ in (3), so there are at most two
disagreements in total. The two rounded rows use distinct basis
rows. Otherwise $|\langle x,y\rangle|\ge n-4$ after aligning
their phases, contradicting (3)'s energy hypothesis. We have
recovered a Hadamard matrix at distance at most two. Distance
zero would give just one colour on each side.

## 2. The converse and the energies

One or two changes always give a mixed matrix. Some row or column
has exactly one change and another on that side has none.
A single edit gives $n-1$ links of squared modulus three.
For two edits in distinct rows $i,j$ and distinct columns $a,b$,
the links to the other rows contribute $6(n-2)$. The new
inner product of $i,j$ has the form
$$
 (\rho-1)z_a+(\bar\sigma-1)z_b,
$$
where $\rho,\sigma\in\{\omega,\bar\omega\}$ are the multipliers
and $z_k$ is the original entry in row $i$ times the conjugate
entry in row $j$ in column $k$. The squared modulus is $0,3,9$
or $12$ since the two summands have modulus $\sqrt3$ and their
ratio is a sixth root. All four possibilities occur by varying
the multipliers and $z_a/z_b$. Indeed the multiplier ratio
$(\rho-1)/(\bar\sigma-1)$ ranges over both cosets of $\mu_3$,
and any prescribed $z_a/z_b$ is possible with $a\ne b$ by balance.

For two edits in one row, the projection onto the original row
gives $Q=n^2-|n-2+\rho+\sigma|^2$, namely $6(n-2)$ or
$6(n-2)+3$. Adjunction handles a common column. Every listed
value is strictly below the cutoff in (1).

## 3. A single component size product in the pure case

Put $T=(HH^*-nI)/3$, $S=(H^*H-nI)/3$, and
$D=\|T\|_F^2=\|S\|_F^2=2Q/9$. For a pure matrix these are
Eisenstein matrices. If $Q>0$, the projection argument in
[the two-sided bound](pure-degree.md), Section 1, gives $D\ge n$.
Suppose $D<4n/3-4\sqrt{2n}$. The same proof up to the final
contradiction gives the asserted complete bipartite components,
rank-one edge blocks and common sign. These steps use oddness
and the norm restriction only to ensure $T,S\ne0$, which holds
here. Third-root scalings on each part remove the phases, by
factoring a rank-one block with all entries in $\mu_3$ after
division by the common sign.

For a component with part sizes $p,q$, the nonzero eigenvalues
are $\pm\sqrt{pq}$. Fix one occurring product $s$. Let $T_s,S_s$
retain just the components of that product on their respective
sides, zero elsewhere. Since $TH=HS$, applying a polynomial
equal to the identity on $\pm\sqrt s$ and zero on the other
eigenvalues and at zero gives
$$
 H S_s H^*=nT_s+3T_s^2.
$$
At an edge of $T_s$ the quadratic term vanishes. Thus $S_s$
has at least $n$ nonzero entries, by the triangle inequality.
As $D<2n$ this permits only one product.

## 4. Saturation of the pure bound

In fact one can analyze $D=n$ directly for all $n$. If $u,v$
count the active vertices of $T,S$, projection as in Section 3
gives $D\ge n\max(v/u,u/v)$, so $u=v$. Each active degree is at
least $h=n/u$ and the sum of the weighted degrees is $n$.
Consequently all edges have unit weight in modulus and every
active degree equals $h$.

Take the projection $P$ off the isolated columns of $H$.
It has diagonal $1/h$ and contains the columns of $T$ in its range.
For any such nonzero column $t$, the rank-one projection $tt^*/h$
has the same diagonal as $P$ throughout the support of $t$.
Their positive semidefinite difference thus has zero rows and
columns there. At a shared coordinate, the corresponding column
of $P$ determines the line of $t$. This proves proportionality
at shared neighbours, giving complete bipartite components as
before. The same holds for $S$.

At every edge $ik$ of $T$ we have $(T^2)_{ik}=0$, so equality
holds in the triangle inequality for $(HSH^*)_{ik}=nT_{ik}$.
Thus $H_{ij}S_{jl}\overline{H_{kl}}=T_{ik}$ for **every**
edge $jl$ of $S$. This gives a common sign $\epsilon$ for all
edge weights up to third roots. Normalize the phases on each
part as in Section 3. Now $H_{ij}=H_{kl}$, making the active
submatrix constant on each product of a row part and a column
part. Call its array of constants $B$ of order $w=u/h=n/h^2$.
The spaces of part constants are the images of $T$ and $S$, so
the intertwining equations for $H,H^*$ restrict to them. In
normalized part indicators the restriction of $H$ is $hB$.
Consequently
$$
 BB^*=wI+(3\epsilon/h)P_0
$$
with $P_0$ the permutation exchanging paired parts. Integrality
forces $h\mid3$. If $h=3$ and $w>2$, then $B$ contains orthogonal
rows and $3\mid w$. But a sum of $w$ third roots then vanishes
modulo $1-\omega$ and cannot be a unit, contrary to the paired
entry. So $h=1$ unless $n=18$. This proves the equivalence
claimed for large orders, since a matching gives $D=n$ immediately.

## 5. The largest determinant below Hadamard at all orders

Let $3\mid n$, $n\ge6$ and $Q>0$. We show that
$$
 |\det H|^2/n^n\le 1-z,\qquad z=3(n-1)/n^2,
$$
with equality precisely for single edits. Suppose the left-hand
side is at least $1-z$. We first claim that $Q<9(n+1)/2$.

Indeed $L=-\log(|\det H|^2/n^n)$ satisfies
$$
 nL\le n\left(z+\frac{z^2}{2(1-z)}\right)<3+\frac{3}{2(n-3)} .
$$
If $Q\ge9(n+1)/2$, the [moment estimate](third-moment.md) gives
$$
 nL\ge\frac{Q}{n+2\sqrt{2Q}/3}\ge
 \frac{9(n+1)}{2(n+2\sqrt{n+1})}.
$$
For $n\ge15$ this contradicts the preceding bound. One can use
$2\sqrt{n+1}\le(n+17)/4$ and clear denominators.
For $n=6,9,12$ the [determinant envelope](../../paper/paper.tex)
bounds the normalized square by $(1-s)^{n-1}(1+(n-1)s)$ for
$s=\sqrt{2Q/(n^3(n-1))}$. This expression is decreasing, and
already strictly less than $1-z$ at the respective lower bounds
$240/1000,123/1000,77/1000$ for $s$. This proves the claim.

In the pure case $n\le D<n+1$, hence $D=n$. By Section 4 the
perturbation is bipartite, so its eigenvalues occur in opposite
pairs. Multiplying the paired factors and using $-\log(1-x)\ge x$
gives $nL\ge Q/n=9/2$, a contradiction.

On any mixed side take a largest colour class of size $b$.
If $b\le n-2$, then $n/3\le b\le n-2$ and $b(n-b)\ge2(n-2)$.
The cross pairs alone cost at least $6(n-2)$, leaving less
than nine for the class itself. Thus these $b$ rows are mutually
orthogonal, taking the adjoint if necessary. Projecting them
out of each remaining row removes at least $3b/n$ in squared
norm. Hadamard's inequality now gives
$$
 nL\ge -n(n-b)\log(1-3b/n^2)\ge 6(n-2)/n\ge4 ,
$$
again impossible.

There is therefore just one exception, and the [colour rule](two-exceptions.md)
gives $Q\equiv6\bmod9$. This forces the other side to be mixed as
well, with one exception. On each side the ordinary graph has
degree sum
$$
 \le 2(Q-3(n-1))/9 <(n+5)/3.
$$
This is less than $n/2$ after using evenness for $n=6,9$.
In particular there are ordinary isolates on each side.
If both ordinary graphs were nonempty, let $u\ge v$ be their
active counts. Section 2 of the [degree proof](degree-bound.md)
now gives $(u+1)(v+1)\ge2n$ and degree sum at least
$n(u-1)/(v+1)$ on the larger support. Since $u\ge3$, this
is at least $n/2$, a contradiction.

We are left with $n-1$ mutually orthogonal rows up to adjunction.
Writing them as $X$, complete them by a row $a$. Indeed,
$nI-X^*X$ has rank one and diagonal one. Its entries are
Eisenstein units congruent to one modulo $1-\omega$, hence third
roots, so this complement has the form $a^*a$ for a ternary row. For the actual remaining
row $x$, write $p,q,r$ for the counts of the three roots in $x/a$.
Then
$$
 |\det H|^2/n^n=|\langle x,a\rangle|^2/n^2
 =1-3(pq+qr+rp)/n^2.
$$
Positive energy requires at least two positive counts. The sum
$pq+qr+rp$ is then at least $n-1$, with equality exactly for
the counts $n-1,1,0$ in some order. A phase change of $a$
finishes the characterization. Every single edit attains equality.

For $n=3$ formula (2) for the value still holds. Subtract the
first row from the others to see that the norm of the determinant
is a multiple of nine. The only multiple strictly between nine
and 27 is 18, which is not an Eisenstein norm since 2 is inert.
A single edit of the Fourier matrix gives nine. The equality
description need not hold here. For instance the matrix of ones
with entries $(2,3),(3,2)$ replaced by $\omega,\bar\omega$ has
determinant of norm nine and three distinct row colours.
