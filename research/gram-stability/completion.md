# Completing all but three orthogonal rows

Let $3\mid n$, $n\ge3$, and let $B$ have $n-k$ mutually orthogonal rows
of length $n$, all entries in $\mu_3=\{1,\omega,\omega^2\}$ where
$\omega=\exp(2\pi i/3)$. Keep these rows and their coordinates fixed.
Count completions up to permuting the new rows and multiplying each
new row by a third root. Put
$$
 R=nI-B^*B,\qquad c_j=\sum_i \log_\omega B_{ij}\pmod3
$$
where the logarithm denotes the exponent.

**Theorem.** For $k=1,2$ there is exactly one completion. For $k=3$
the following table is exhaustive.

| Condition | Number of ternary completions |
|---|---|
| At least two column colours $c_j$ | One |
| One colour, no entry of $R$ in $-3\mu_3$ | Three |
| One colour, some entry of $R$ in $-3\mu_3$ | Zero |

In the last case, even one more orthogonal ternary row is impossible.
In all cases the new rows can be taken over sixth roots. Thus at odd
orders $n$ that are not norms from $\mathbb Q(\omega)$ there cannot
even be $n-3$ orthogonal ternary rows. A sixth-root completion would
make $n^n$ a norm, and division by the norm of $n^{(n-1)/2}$ gives
a contradiction.

The small dimension of the complement makes the problem one of
positioning bases of lines. The sign of each pairing of different
bases is essential.

## 1. The complementary frame

Since $BB^*=nI$, $R/n$ is an orthogonal projection of rank $k$.
Write $R=Z^*Z$ with columns $z_j\in\mathbb C^k$. Then
$\|z_j\|^2=k$ and $ZZ^*=nI$. All such realizations differ by a
common unitary on the left, since the Gram determines the isometry
between the spanning sets. A realization over the alphabet gives
the required new rows by stacking $B$ and $Z$.

Let $\pi=1-\omega$ and $\delta=\omega-\omega^2$. In the Eisenstein
integers $\pi^2=-3\omega$ and $\delta\equiv\pi\bmod3$. Expansion
of $\omega^u$ modulo $3$ gives
$$
 R_{ij}\equiv k+\delta(c_j-c_i)\pmod3 .                       \tag{1}
$$
In particular $R_{ij}\equiv k\bmod\pi$. The norm is
$|a+b\omega|^2=a^2-ab+b^2$, and the units are $\pm\mu_3$.

For $k=1$ the entries have modulus one and residue one modulo
$\pi$, so normalizing $z_1=1$ proves the assertion. For $k=2$,
the modulus bound two and residue $-1$ leave only
$2\mu_3$ and $-\mu_3$ by the norm formula. Vectors on a common
line differ by a third root. Take one vector per line and make
its pairing with the first $-1$ by third-root scalings. For two
further lines with pairing $z$, the three-vector Gram determinant
is $2+2\operatorname{Re}z=0$, forcing $z=-1$. The resulting
Gram $3I-J$ has size two or three. Realize its columns in order by
$$
 (1,1)^T,\quad(\omega,\omega^2)^T,\quad(\omega^2,\omega)^T
$$
as far as needed, then restore all phases and repetitions.
After normalizing the first column, a row permutation fixes the
second as displayed. They span, proving uniqueness.

## 2. The geometry for three missing rows

Now $k=3$. By (1), entries within a colour are divisible by three.
They therefore vanish or belong to $\pm3\mu_3$. The corresponding
vectors lie on perpendicular or identical lines. Between colours
the norm is three modulo nine, since division by $\delta$ gives
a nonzero residue modulo $\pi$. The modulus is at most three, so
$$
 z_i^*z_j\in\delta\mu_3\quad\text{if }c_j=c_i+1,
 \qquad
 z_i^*z_j\in-\delta\mu_3\quad\text{if }c_j=c_i-1.              \tag{2}
$$
The sign follows from (1).

Consider a line of multiplicity $m$ in a colour of size $h$.
Test $ZZ^*=nI$ on a unit vector on the line. Each copy contributes
three and each of the $n-h$ vectors of other colours contributes
one. Thus $3m+n-h=n$. Each nonempty colour consists of exactly
three perpendicular lines, each of multiplicity $h/3$.
In the presence of another colour all repetitions on one line
differ by third roots, by pairing with any vector of that other
colour in (2).

Use the two bases with columns indexed by $\mathbb F_3$,
$$
 P_{xy}=\omega^{xy},\qquad N_{xy}=\omega^{x^2+xy}.
$$
They have Gram $3I$ and
$$
 (P^*N)_{xy}=\delta\,\omega^{-(y-x)^2}.                       \tag{3}
$$
Indeed the sum of $\omega^{a u^2+b u+c}$ over $u\in\mathbb F_3$
is $a\delta\,\omega^{c-a b^2}$ for $a=\pm1$, by translating
the variable. For $a=0$ the sum is zero unless $b=0$, in which
case it is $3\omega^c$.

## 3. Existence and the sign obstruction

For one colour, send the representatives of the three lines to
the columns of $P$ by a common unitary. The repetitions have
multipliers in $\pm\mu_3$. This gives a sixth-root completion,
ternary when no negative pairing occurs. If $R_{ij}\in-3\mu_3$,
then $z_j=-\eta z_i$ for some $\eta\in\mu_3$. Every row
orthogonal to $B$ is in the row span of $Z$, so its coordinates
at $i,j$ have this same relation. No ternary row can satisfy it.

For at least two colours choose two consecutive ones $c,c+1$,
and let $A,D$ consist of representatives of their lines. Then
$A^*D/\delta$ is a ternary Hadamard matrix of order three by
(2) and $AA^*=D^*D=3I$. All such matrices are equivalent by
row and column permutations and third-root scalings. This follows
by making the first row and column all ones, since the two other
rows must then be the two orders of the remaining roots.
Hence by ordering and phasing the representatives we can arrange
$A^*D=P^*N$. The common unitary sending $A$ to $P$ sends $D$ to
$N$. These changes of representatives require only third roots
when we restore the original columns.

Any vector $w$ of the last colour now has $P^*w=-\delta t$ for
a ternary column $t$, and $N^*w$ has entries in $\delta\mu_3$.
Thus $w=Pt/\delta$. Write $t_x=\omega^{a x^2+b x+c'}$ by
interpolation on three points. If $a=0$, $w$ is a coordinate
vector times $-\delta\omega^{c'}$, contradicting the sign of
$N^*w$. If $a=-1$, the quadratic sum gives
$w_y=-\omega^{c'+(b+y)^2}$, proportional to a column of $N$,
again impossible. Hence $a=1$, giving
$w_y=\omega^{c'-(b+y)^2}$. This realizes every column over
third roots.

## 4. Counting completions

In any ternary realization with $P$ as first basis, another
completion is obtained by a unitary $U$ with $UP$ ternary.
By phasing and permuting its rows make the first two columns
of $UP$ equal to those of $P$. Their orthogonality gives this
normalization uniquely. The third column then forces
$$
 UP=P D_e,\qquad D_e=\operatorname{diag}(1,1,\omega^e),
 \qquad e\in\mathbb F_3 .
$$
With only the first basis all three possibilities work.
If $N$ also occurs, (3) gives
$$
 (UN)_{zy}=\frac{\delta}{3}
 \sum_{x\in\mathbb F_3}\omega^{zx+e(-x^2+x)-(y-x)^2},
$$
because $-x^2+x$ is the indicator of $x=2$. The quadratic
coefficient is $-1-e$. Coefficient zero gives zeros and
entries of modulus $\sqrt3$. Coefficient one gives negative
third roots by the quadratic sum. Only $e=0$ remains, as claimed.

## 5. An obstruction even at orders with exact matrices

Let $F$ be any ternary Hadamard matrix of order $l$, including
$l=1$. Put $n=6l$ and
$$
 T_0=P\otimes\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$
For $1\le a<l$ take $T_a$ to be the ternary Hadamard matrix
with row exponents
$000000,001122,010221,012012,022101,021210$. Each difference
between distinct rows contains each exponent twice.
The block array with blocks $F_{ab}T_a$ is sixth-root Hadamard
by the orthogonality of $F$ and $T_a$. Delete the three rows of
the zeroth block row using $(1,-1)$. All remaining entries are
ternary. Each consecutive pair of columns in a block of the
deleted rows consists of opposites, so the complementary Gram
has entries $-3$. No ternary extension exists. Replacing $T_0$
by the displayed ternary matrix of order six at the outset gives
a ternary Hadamard matrix at this very order.
