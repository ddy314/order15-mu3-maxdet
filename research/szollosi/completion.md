# Completing columns over the sixth roots of unity

An $n\times(n-h)$ matrix $P$ over $\mu_6$ is partial
if $P^*P=nI$. The rows and the given columns stay fixed. We count
completions up to permutation and sixth-root scaling of the new columns.

**Theorem 1.** At every order, any partial matrix with at most two
columns missing completes to a $BH(n,6)$. For three missing assume
$n$ is even or an Eisenstein norm, as is necessary for a full
matrix. When $3\nmid n$, write
$z=e^{\pi i/3}$, replace each $z^j$ in $P$ by $(-1)^j$, and call the
result $S$. Form

$$
D=nI-SS^T \quad\text{over }\mathbb F_3.
$$

If $D$ has no zero row, the three columns can be filled. If $D$ has
a zero row, **even one more column is impossible**. Both possibilities
occur. In particular the unconditional bound of two is sharp.

The [classification for three missing columns](triples.md) includes
$3\mid n$ and determines the exact count at **every** order.
The possible counts are $0,1,2,3,7,12$. The proof below gives
the underlying integral factor and a shorter count for large primes.

**Theorem 2.** For $n=2p$ with $p$ prime and $p>27$, suppose $h\le3$
and completion is possible. Reduce $P$ modulo 2, sending $z$ to a root
of $t^2+t+1$ in $\mathbb F_4$. Its rank is $p$ or $p-1$. The respective
numbers of completions are one and three.

Thus at order 134 it suffices to construct **131 orthogonal columns**
passing the ternary test, or any 132 orthogonal columns. Rank 67 or 66
over $\mathbb F_4$ then decides the count. No development group or block
form is assumed. These results do not furnish the 131 columns.

## 1. One module supplies mutually compatible columns

Put $E=\mathbb Z[z]$ with $z^2=z-1$. Its norm is
$N(a+bz)=a^2+ab+b^2$. The units are $\mu_6$, and 2 is not a norm
since every norm is 0 or 1 modulo 3. The equilateral triangles
of side one with vertices in $E$ give covering radius $1/\sqrt3$.
In particular $E$ is Euclidean.

### The determinant condition

For a full matrix, $n^n$ is the norm of its determinant. For odd
$n$ this forces $n$ itself to be a norm in $E$. Indeed $n$ is
then a norm in the fraction field, and every positive integer
which is such a norm is an integral norm. In the prime factorization
the inert primes have even exponent, since a rational denominator
contributes a square. The other rational primes are themselves
norms by unique factorization, using $N(1-z^2)=3$ at three.

For $h=1,2$ the partial matrix already forces this condition.
Put $D_0=nI-PP^*$ and choose $h$ indices $I$ with
$\det (D_0)_{I,I}>0$, possible since $D_0/n$ is a projection of
rank $h$. Writing $P_I$ for the indicated rows gives

$$
|\det P_{I^c}|^2
=\det(nI_{n-h}-P_I^*P_I)
=n^{n-2h}\det (D_0)_{I,I}
$$

by interchanging the factors in $\det(I-AB)=\det(I-BA)$.
The last minor is one for $h=1$. For $h=2$ it is $4-N(a)$
for an Eisenstein integer $a$, hence one of $1,3,4$. These
are all norms, so $n^n$ is a norm in the fraction field as required.

Henceforth suppose $n$ is even or an Eisenstein norm.

### A self-dual module

In $V=(E/nE)^n$ use the Hermitian form $x^*y$. Take any submodule
$C=C^\perp$. Collect the columns

$$
\mathcal A(C)=\{x\in\mu_6^n:x\bmod n\in C\}/\mu_6.
$$

Two representatives have inner product in $nE$ and of modulus at
most $n$. A nonzero such product forces equality in Cauchy–Schwarz,
so the two represent the same line. Thus **all** distinct lines
collected this way are orthogonal.

For $n=134$ this construction can be made entirely over fields.
One chooses a Hermitian self-dual subspace of $\mathbb F_4^{134}$
and an arbitrary subspace $U$ of $\mathbb F_{67}^{134}$. In the two
reductions $z\mapsto30,38$ modulo 67 use $U$ and its ordinary
perpendicular, respectively. Indeed $30+38\equiv1$ and
$30\cdot38\equiv1\bmod67$, so conjugation interchanges the two
factors. The Chinese remainder theorem gives exactly all the $C$.
This yields a criterion involving just a count. A $BH(134,6)$ exists
if and only if some choice supplies at least 132 lines. Every choice
supplies either 134 or at most 131, as we prove below.

### Extension and recovery

For a submodule $R\subseteq V$ we have
$|R||R^\perp|=|V|=n^{2n}$. Indeed the coefficient of $z$ in
$x^*y$ is a perfect additive pairing modulo $n$ on the two
coordinates of each entry. Vanishing of that coefficient on a
submodule also gives vanishing of the constant coefficient, by
multiplication by $z$. The size formula follows by the usual
orthogonality of characters.

Here is an explicit self-dual submodule $B$. If $n=N(u)$ take
the multiples of $u$ in every coordinate. This is isotropic of
size $n^n$. For even $n$ we can always proceed as follows.
Work at each prime
power $\ell^a$ exactly dividing $n$.

* For $\ell=3$ use the multiples of $(1-z^2)^a$ in every coordinate.
  They are self-dual since $(1-z^2)^2=-3z^2$.
* For $\ell\ne3$ choose $u$ with $N(u)\equiv-1\bmod\ell^a$.
  At odd $\ell$ the sets of squares and of values $-1-3b^2$ modulo
  $\ell$ intersect by their sizes. This gives a solution of
  $N(c+b\sqrt{-3})=-1$ modulo $\ell$. One partial derivative is
  nonzero, so a correction by a multiple of each successive power
  of $\ell$ lifts the solution. At 2 start with $1+0z$ and use
  the odd derivative in the second variable of $N(c+bz)$.
  In disjoint pairs of coordinates use the line generated by
  $(1,u)$. Each line equals its perpendicular.

Combine these submodules by the Chinese remainder theorem.
For any $R\subseteq R^\perp$, the submodule

$$
C=R+(B\cap R^\perp)
$$

is isotropic and contains $R$. Its size is
$|R|\,|V|/(|B+R|\,|B\cap R|)=|V|/|B|=n^n$, so it is self-dual.
In particular the columns of any partial matrix lie modulo $n$
in some such $C$.

Conversely a full matrix $H$ determines exactly one $C$. Its column
span modulo $n$ is isotropic. Since $HH^*=nI$ we have
$nE^n\subseteq HE^n$, and $[E^n:HE^n]=|\det H|^2=n^n$.
The span already has size $n^n$. Two different self-dual extensions
that supply full matrices therefore give different completions,
and the orthogonality of $\mathcal A(C)$ allows at most one per $C$.

## 2. The missing columns form a small Hermitian lattice

For any self-dual extension of the given columns set

$$
L=\{x\in E^n:x\bmod n\in C\},\qquad
\langle x,y\rangle=x^*y/n.
$$

This is a positive integral Hermitian lattice of determinant one.
Indeed the index $n^n$ is the squared modulus of the determinant
of an $E$-basis matrix, and division of the form by $n$ cancels
that factor. Every given column is a vector of squared length one.
Such a vector splits off by integral orthogonal projection. The
remaining lattice has rank $h$ and determinant one.

**Small-rank lemma.** A positive integral Hermitian lattice over $E$
of determinant one and rank at most three has an orthonormal basis.

**Proof.** A shortest nonzero vector is primitive and extends to an
$E$-basis. If its squared length is $m$, every nonzero vector of
the projected lattice perpendicular to it has squared length at
least $2m/3$. Indeed a lift can be adjusted by an $E$-multiple of
the shortest vector to have squared length at most $m/3$ in that
direction. Repeat in the projected lattice, which need not be
integral. The determinant in rank $h$ is therefore at least
$m^h(2/3)^{h(h-1)/2}$ by Gram–Schmidt. For $1\le h\le3$ this gives
$m\le(3/2)^{(h-1)/2}<2$. Integrality forces $m=1$. Split off this
unit and induct. $\square$

Let $W$ consist of the resulting $h$ columns in $E^n$. Since $[P\ W]$
is orthonormal for the scaled form,

$$
WW^*=nI-PP^*.
$$

Every row of $W$ has squared length $h$. For $h\le2$ all its
entries must be units because 2 is not a norm. This proves the
unconditional assertion, inside **every** self-dual extension.
In particular a module with $n-2$ flat lines supplies all $n$.

With one missing column the count is one. For two, choose two
independent rows of $W$ and scale the columns so that the first
is $(1,1)$. If the inner product is nonzero it determines the
other row up to interchange of coordinates, since two unit
complex numbers with given nonzero sum are the endpoints of a
unique chord. These rows then determine every row from the Gram
matrix. If all independent pairs are orthogonal, the rows are
unit multiples of two perpendicular representatives. The second
can be $(u,-u)$ for any $u\in\mu_6$, giving three choices up to
interchange. This also proves uniqueness in the former case
whenever any independent pair has nonzero product.

For $h=3$ the only other possibility in a row is a permutation
of the norms $(3,0,0)$. The elements of norm three are divisible
by $\delta=1-z^2$, and $E/\delta E=\mathbb F_3$ with $z\mapsto-1$.
A row of this second kind would give a zero row of $WW^*$ modulo
$\delta$, hence of $D$. If $D$ has no zero row every entry of $W$
is a unit, again in every extension.

For the converse when $3\nmid n$, any further orthogonal column $x$ satisfies
$(nI-PP^*)x=nx$. A zero row modulo $\delta$ would force the
corresponding entry of $x$ to vanish modulo $\delta$ since $3\nmid n$.
A unit cannot do so. This last argument works for any $h$.

### Sharpness at order ten

Use the digits $j$ for the entries $z^j$ of the following $10\times7$
matrix.

```
0000000
0002244
0020424
0044220
0441441
3155034
1355304
4014441
1424045
4142405
```

For a short verification let $F$ be its first four rows, $B$ the
last six and

$$
T=\begin{pmatrix}
1&1&1\\1&-1&-1\\-1&1&-1\\-1&-1&1
\end{pmatrix},\qquad
W=\begin{pmatrix}T\\(2z-1)(I_3\otimes\mathbf1_2)\end{pmatrix}.
$$

Using $z^2=z-1$, the displayed rows give
$FF^*=6I_4+J_4$, $BB^*=I_3\otimes(10I_2-3J_2)$ and
$FB^*=(2z-1)(T\otimes\mathbf1_2^T)$, where $J$ denotes all ones.
Thus $PP^*+WW^*=10I$. This square factorization proves $P^*P=10I$.
The last six rows of $D$ vanish, so this partial matrix cannot grow.
For the other outcome, deleting three columns from the real Hadamard
matrix of order four gives an example.

## 3. Counting the completions

Assume $n=2p$, $p>27$ prime, $h\le3$ and a completion
$H=[P\ W]$ exists. We have proved that completions are in bijection
with self-dual extensions. We count the choices at $p$ and 2 separately.

At $p$ the given columns already span the full column module
modulo $p$. Indeed some $h\times h$ minor of $W^*$ is nonzero and
its norm is at most $h^h\le27$ by Hadamard's inequality for $h>0$.
It is a unit modulo $p$, even when $p$ splits. Thus $W^*$ is
surjective modulo $p$. From $WW^*=-PP^*\bmod p$ we get the assertion.
For $h=0$ it is immediate.

At 2 the full column space and the full row space both have
dimension $p$ over $\mathbb F_4$ by self-duality. Put
$r=\operatorname{rank}_{\mathbb F_4}P$. The kernel of projection
of the full row space onto the given positions has dimension $p-r$.
It lies in the last $h$ positions and is totally isotropic for the
Hermitian form, since $HH^*=0\bmod2$.
Thus $p-r\le\lfloor h/2\rfloor\le1$.

When $r=p$ the extension is unique. For $r=p-1$ let $U$ be the
given column span over $\mathbb F_4$. Then $U^\perp/U$ is a
nonsingular Hermitian plane. Its isotropic lines parametrize the
extensions. In orthonormal coordinates they are $(1,t)$ for the
three nonzero $t\in\mathbb F_4$, since each has norm one. Such
coordinates exist by splitting off a vector of nonzero norm. If
the norm vanished identically, expanding the norm of $x+ty$ for
all $t\in\mathbb F_4$ would contradict nonsingularity by the
nondegenerate trace pairing. This proves Theorem 2.
