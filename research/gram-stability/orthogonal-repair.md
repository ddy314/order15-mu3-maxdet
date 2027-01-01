# Repair from a large orthogonal family and a sharp obstruction

Let $X$ be a ternary matrix of order $n$ and write
$$
 Q=\|XX^*-nI\|_F^2/2,\qquad \mathcal H_n=BH(n,3).
$$
Assume $n-k$ of its rows are mutually orthogonal. The same result
holds with columns in place of rows. The omitted set need only
meet every nonzero off-diagonal Gram entry.

**Theorem.** For any sequence with $k\ge1$ and $k^2 Q=o(n^2)$, at each sufficiently large order one of the
following alternatives applies, with uniform asymptotic estimates.

* There is an exact ternary Hadamard matrix agreeing with the
  specified orthogonal family, at distance
  $Q/(3n)\,(1+o(1))=o(n)$ from $X$. It is the unique nearest
  exact matrix.
* Every exact ternary Hadamard matrix is at distance at least
  $n-o(n)$, and $Q\ge(9-o(1))n$.

In particular, for every $\epsilon>0$, at energy at most
$(9-\epsilon)n$ a matrix with $n-o(\sqrt n)$ orthogonal rows is
a change of at most two entries of a ternary Hadamard matrix.
No list of candidates is needed by the [decoder](decode.md).

The constant nine is sharp already at $k=3$. At infinitely many
orders the second case occurs with the exact values
$$
 Q=9(n-3),\qquad d(X,\mathcal H_n)=n-3,\qquad
 \frac{|\det X|^2}{n^n}=1-\frac{9(n-3)}{n^2}.                 \tag{1}
$$
These examples attain the far endpoint of the decoding alternative.
The orthogonal rows in them **can** be completed. The obstruction
is to a nearby completion.

## 1. From one orthogonal family to two

We may take $Q>0$, hence $Q\ge1$ by integrality and $k=o(n)$.
Write $X=\binom B A$ with $BB^*=nI_{n-k}$ and $A$ having $k$
rows. Set
$$
 P=nI-B^*B,\qquad E=AA^*-nI,\qquad C=X^*X-nI=A^*A-P .
$$
Here $P$ is positive semidefinite with diagonal $k$ and $P^2=nP$.
Also $\|E\|_{\rm op}\le\sqrt{2Q}$ and $\|C\|_F^2=2Q$. For
large $n$, orthogonality of two rows implies $3\mid n$, so each
nonzero entry of $C$ has modulus at least $\sqrt3$. Indeed it
is a multiple of $\pi=1-\omega$ since every third root is one
modulo $\pi$.

The key identity is
$$
 nC=A^*A C+C P-A^*E A .                                     \tag{2}
$$
It follows by subtracting $P^2$ from $(A^*A)^2$. Let
$e_i=\sum_j|C_{ij}|^2$. The absolute row sum of $C$ at $i$ is
at most $e_i/\sqrt3$. Both $A^*A$ and $P$ have entries bounded
in modulus by $k$. If $C_{ij}\ne0$, (2) gives
$$
 3n\le k(e_i+e_j+\sqrt{6Q}) .
$$
As $k\sqrt Q=o(n)$, either $e_i\ge n/k$ or $e_j\ge n/k$.
The set $L$ of all these large rows of $C$ has size
$$
 l\le 2kQ/n,\qquad kl=o(n).
$$
All $n-l$ columns of $X$ outside $L$ are mutually orthogonal.

## 2. A unitary completion with a small exceptional rectangle

Realize $P=Z^*Z$ with $Z$ of size $k$ by $n$. On columns
outside $L$ the Grams of $Z$ and $A$ coincide. The isometry
between the corresponding column spans extends to a unitary on
$\mathbb C^k$, so we may arrange that these columns coincide.
Now
$$
 W=\binom B Z,\qquad W^*W=nI,\qquad D=X-W
$$
and $D$ is supported on a rectangle of size $k$ by $l$.
There is no alphabet restriction on $Z$ at this stage.
If $W$ is ternary, its distance $t$ to $X$ is at most $kl=o(n)$.
Then [the minimum distance](second-distance.md) gives uniqueness
and the [energy expansion](separation.md) gives
$Q=3nt+O(t^2)$ as required.

If $W$ is not ternary, no exact ternary $H$ can be within
$n/2$ entries of $X$. Otherwise the [energy profile](paths.md)
would give $t=d(H,X)\le 2Q/(3n)$ and thus $kt=o(n)$.
Let $u$ of the rows of $B$ differ from their counterparts in
$H$. Each of these row differences is perpendicular to the
$n-k-u$ fixed rows of $H$. A nonzero vector in the span of
$k+u$ orthogonal ternary rows has support at least $n/(k+u)$,
by bounding each squared coordinate by $(k+u)/n$ times its
squared norm. Hence $u>0$ would imply
$t\ge nu/(k+u)\ge n/(k+1)$, impossible.
With $u=0$, every remaining difference between $H$ and $W$
belongs to the span of just $k$ rows of $H$ and has support
at most $l+t=o(n/k)$. Thus $H=W$, again impossible. Applying
the energy profile once more gives distance at least $n-o(n)$.

## 3. The minimum cost of a nonternary rectangle

Shrink to the $r$ nonzero rows and $s$ nonzero columns of $D$.
For any nonzero row $d$ of $D$, of squared norm $b$, take its
inner products with all $n-r$ unchanged rows of $W$. They are
the corresponding off-diagonal row Gram entries of $X$.
Their squared moduli sum to at least $(n-rs)b$, since each
omitted row of $W$ has squared norm $s$ on the $s$ columns by
unitarity and the $n-s$ unchanged entries of that row. Their
sum is also at most $nb$. In particular
$$
 Q\ge(n-rs)\|D\|_F^2 .                                       \tag{3}
$$

The unchanged rows of $X$ have a common exponent sum modulo
three by the [colour rule](completion.md), equation (1) or its
direct expansion for rows. If the changed row in $X$ has a
different colour then each of the $n-r$ inner products costs
at least three in squared modulus. Hence $b\ge3(1-r/n)$.
If the colour agrees, at least one of the inner products is
nonzero since $rs=o(n)$. It is divisible by three and has
modulus at most $\sqrt{sb}$, so $b\ge9/s$.

Transposition interchanges $r,s$. Therefore we may assume
$r\ge s$. If $r\ge3$, then
$$
 \|D\|_F^2\ge r\min\{3(1-r/n),9/s\}\ge9(1-r/n).
$$
Together with (3) this proves the threshold.

It remains to show that if $r,s\le2$ the completion $W$
is ternary. In a row of $D$ let the two possibly nonzero
entries be $x,y$ in columns $a,b$, allowing a dummy zero.
For each unchanged row $i$ of $W$, the pairing just used is
congruent to a fixed multiple of $\pi$ modulo three. Multiplying
by $X_{ia}$ leaves this residue unchanged, since $\pi^2=-3\omega$.
Thus
$$
 x+y X_{ia}\overline{X_{ib}}
$$
lies in one fixed coset of $3\mathbb Z[\omega]$ contained in
$\pi\mathbb Z[\omega]$. At least two different phases occur
because columns $a,b$ of $W$ are orthogonal and their pairing
on the omitted rows has modulus at most $r$ by Cauchy–Schwarz.
Subtracting gives $y\in\pi\mathbb Z[\omega]$ since a difference
of distinct third roots is an associate of $\pi$. Then
$x\in\pi\mathbb Z[\omega]$ as well. Every entry of $W$ is
therefore an Eisenstein integer congruent to one modulo $\pi$.
Each has modulus at least one, so the row norms force all moduli
to be one. The only units in this residue class are the third
roots. This finishes the proof of the alternatives.

## 4. An example with exact equality on the far side

Take a ternary Hadamard matrix $K$ of order $l>4$ with first
row and column all ones, for example a ternary Fourier power,
and put $n=3l$. In $H=K\otimes F$ use
$F_{xy}=\omega^{xy}$ for $x,y\in\mathbb F_3$. Write
$$
 L=\operatorname{diag}(\omega,1,1),\quad
 R=\operatorname{diag}(\bar\omega,1,1),\quad
 U=FLF^*/3,\qquad V=F^*RF/3 .
$$
Apply $U$ on the first three rows of $H$ and $V$ on the right on
the first three columns. Each individual operation yields a ternary
Hadamard matrix, since $UF=FL$ and $FV=RF$. Applying both gives
a scaled unitary $W$, ternary off the $3$ by $3$ intersection.
In that corner
$$
 (UFV)_{xy}=\omega^{xy}
       +(\omega-1)\mathbf1_{y=0}
       +(\bar\omega-1)\mathbf1_{x=0}+1.
$$
All nine entries belong to $-\mu_3$. Replace this corner by $FL$
to get $X$. The change there is
$$
 (FL-UFV)_{xy}=-1-(\bar\omega-1)\mathbf1_{x=0},
$$
a rank-one matrix of squared Frobenius norm nine.

The first three rows of $X$ agree with the first individual
operation and the other rows with the second. In particular both
row sets are separately orthogonal. For this example write $A,Z$ for the first
three rows of $X,W$ and $B$ for their common remaining rows.
The cross Gram is $AB^*=(A-Z)B^*$ of rank at most one, and
$$
 Q(X)=\|AB^*\|_F^2=9(n-3)
$$
since the first three columns of $B$ have Gram $(n-3)I_3$ by
$(UFV)^* UFV=3I_3$. Thus the nonzero Gram errors are the two
eigenvalues $\pm3\sqrt{n-3}$, giving the claimed determinant.

The first individual operation is at distance $n-3$ from $X$,
since $V$ changes just one row in each of the other $l-1$ blocks
in the first block column. Any ternary Hadamard $Y$ is at
distance at least $n$ from $W$ since $M=Y-W$ satisfies $nM=-YM^*W$.
At an entry of largest modulus each nonzero term on the right
has modulus at most that maximum, and $Y\ne W$ by the corner. Hence $d(X,Y)\ge n-9>3$.
By the [energy profile](paths.md) this distance $t$ satisfies
$t(n-t)\le3(n-3)$, so $t\ge n-3$. This proves (1).
