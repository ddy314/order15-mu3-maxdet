# How many ternary rows can be orthogonal?

Write $\omega=\exp(2\pi i/3)$ and suppose $3\mid n$. Let
$B$ consist of $n-k$ mutually orthogonal ternary rows of length
$n$. Their complementary Gram is
$$
 R=nI-B^*B .
$$
It is positive semidefinite of rank $k$, with diagonal $k$,
and $R^2=nR$. Put
$$
 P(n)=\prod_{\substack{p\ {\rm prime},\ p\equiv2\bmod3\\
                         v_p(n)\ {\rm odd}}}p .
$$

**Theorem.** For $n$ odd, $1\le k\le n$, one has
$$
 3^{k-1} P(n)\le k^k .
$$
In particular the number of missing rows grows at least as
$(1-o(1))\log P(n)/\log\log P(n)$ as $P(n)\to\infty$.
If $P(n)\ge17$, at least **six** rows are missing. Thus at
order 51 every mutually orthogonal set has size at most 45.
No condition on the other rows of a square matrix is required.

The key to the last conclusion is a sharp geometric inequality
also valid at even orders. Among the positive principal minors
of order five of $R$ when $k=5$, there is always one at most
$$
 6^4=1296 .
$$
At order six a single row of ones gives $R=6I-J$, attaining
the bound. Repeating the six vectors of this Gram equally often
also occurs at arbitrarily large orders. In the tensor product
of a ternary Hadamard matrix of order six and one of order $l$,
both with first row all ones, omit the five rows obtained by
pairing the noninitial rows of the first factor with the first
row of the second. The resulting Gram is $(6I-J)\otimes J_l$,
with every positive principal minor of order five equal to
$6^4$. For the first factor one may use the row exponents
$000000$, $001122$, $010221$, $012012$, $022101$, $021210$.
Take any power of three for $l$.

## 1. Arithmetic of the complementary volume

Write $R_I$ for a principal submatrix on $I$. For $|I|=k$,
$$
 \det R_I=n^{2k-n}|\det B_{:,I^c}|^2 .                       \tag{1}
$$
Indeed apply $\det(I-XY)=\det(I-YX)$ to $B_{:,I}/\sqrt n$
and its adjoint, using $BB^*=nI$.

Every minor in (1) is a rational integer, being a real
Eisenstein integer. A prime $p\equiv2\bmod3$ has even valuation
in a nonzero Eisenstein norm, since divisibility by $p$ forces
both coefficients of the element to vanish modulo $p$. Thus
at odd $n$ every positive minor in (1) is a multiple of $P(n)$.
The same norm argument rules out $k=0$ if $P(n)>1$.

Let $\pi=1-\omega$. If $c_j$ is the exponent sum of column
$j$ of $B$, then
$$
 R_{ij}\equiv k+\pi(c_j-c_i)\pmod{3}
$$
by $\pi^2=-3\omega$. In $R_I$ subtract the first row from the
others and the first column from the others. The lower right
block is divisible by three, and the rest of the first row and
column by $\pi$. Each determinant term is therefore divisible
by $3^{k-1}$, since two factors of $\pi$ give a factor of three.
Together with (1), coprimality to $P(n)$ and the Hadamard
inequality on a positive principal minor, this proves the first
bound. The asymptotic assertion follows on taking logarithms.

For $1\le k\le4$ one has $k^k/3^{k-1}<17$. If $k=5$ and
$P(n)\ge17$ the positive minors in (1) are at least
$3^4\cdot17=1377$. The geometric assertion will exclude this.

## 2. Large volumes force real pairings

Let $k=5$ and suppose every positive principal minor of order
five exceeds $1296$. By divisibility by $3^4$ each is at least
$1377$. Multiply columns of $B$ by third roots to make all
column colours zero. This is possible since $n-5\equiv1\bmod3$,
and leaves all principal minors unchanged. Then
$$
 R_{ij}\equiv -1 \pmod3 .
$$
View $R$ as the Gram of vectors of squared norm five in
$\mathbb C^5$. Proportional vectors are identical. Indeed their
pairing has norm $25$, so is five times an Eisenstein unit since
five is inert. The residue forces this unit to be one.
Every independent subset extends to a basis among these vectors.

First consider two distinct vectors. Their Gram determinant is
$25-|R_{ij}|^2$. The Gram determinant of any other three
vectors is at most $108$. If any pairing among them has squared
modulus at least four, the bound is $5(25-4)=105$ by Fischer's
inequality. Otherwise they have Gram $6I-J$ by the residue rule.
So a pairing of squared modulus at least $13$ between the two
distinct vectors would give a basis determinant at most
$12\cdot108=1296$, impossible. Writing a pairing as $-1+3z$
leaves just
$$
 -1,\quad 2,\quad \eta,\quad\bar\eta,\qquad
 \eta=(1+3i\sqrt3)/2 .
$$
Indeed $|z|<\sqrt3$ forces zero or a unit. The last two
possibilities have squared modulus seven.

Suppose a pair of squared modulus seven occurs in a basis.
For each third vector in that basis let $T$ be the three-vector
Gram. If either further pairing differs from $-1$, then
$\det T\le64$. Indeed write $z_1,z_2,z_3$ for the cyclic
pairings, so
$$
 \det T=125-5\sum |z_i|^2+2\operatorname{Re}(z_1z_2z_3).
$$
For just one nonreal pairing, the other two are $-1,2$ or
$2,2$, giving $63$ or $54$. With two nonreal pairings and
third modulus $t=1,2,\sqrt7$, the upper bound
$55-5t^2+14t$ is at most $64$.

For either remaining basis vector write $x$ for its column
of pairings with the triple. Its squared projection onto the
span of the triple is $x^*T^{-1}x\ge3/8$. If all pairings are
$-1$ this follows from
$$
 \mathbf1^* T^{-1}\mathbf1\ge9/(\mathbf1^*T\mathbf1)\ge9/24
$$
since at least one of the three cyclic pairings has real
part $1/2$. Otherwise use $\|x\|^2\ge6$ and
$\operatorname{tr}T=15$. The Schur complement thus bounds the
basis determinant by $64(5-3/8)^2=1369$, a contradiction.

Consequently all three remaining basis vectors pair to both
ends of the nonreal pair by $-1$. The pair Gram $U$ has
determinant $18$ and $\mathbf1^*U^{-1}\mathbf1=1/2$.
Its Schur complement has diagonal $9/2$ and off-diagonal
moduli at least $3/2$. Its determinant is at most
$(3/2)^3\cdot20$. Indeed after division by $3/2$ the diagonal
is three and the off-diagonal moduli are one or $\sqrt3$.
One large entry gives the bound $3(9-3)=18$, and three unit
entries give at most $27-9+2=20$. The full determinant is at
most $18(3/2)^3\cdot20=1215$. Thus only real pairings occur.

## 3. The graph and the rank

Take one representative of each distinct vector. Join two
when their pairing is two. We claim there is no induced path
on three vertices. Its Gram would be
$$
 T=\begin{pmatrix}5&2&-1\\2&5&2\\-1&2&5\end{pmatrix},
 \qquad \det T=72 .
$$
It is positive definite and has largest eigenvalue below
eight, since the eigenvalues are $6,(9\pm\sqrt{33})/2$.
Extend the triple to a basis. As before, for each remaining
vector its squared projection $x^*T^{-1}x$ is $1/2$ if
$x=-\mathbf1$ and strictly greater than $6/8$ otherwise.
The first value follows from
$T^{-1}\mathbf1=(1/4,0,1/4)^T$. If either projection has the
larger cost, the basis determinant is strictly less than
$72(5-6/8)(5-1/2)=1377$. If both have the smaller cost, the
Schur complement has diagonal $9/2$ and off-diagonal entry
$\pm3/2$, giving determinant $72\cdot18=1296$ for the basis.
This proves the claim.

Each component is therefore a clique. There must be more than
five representatives, since with exactly five, scaling the
vectors by the square roots of their multiplicities gives a
square matrix $Z$ with $ZZ^*=nI$ by $R^2=nR$. Its columns
would be orthogonal, contrary to the residue rule.

Take any six representatives and write $s_i$ for the clique
sizes they induce. Their Gram is
$$
 3I+3\bigoplus_i J_{s_i}-J_6 .
$$
It is singular by rank. The rank-one determinant formula
requires $\sum_i s_i/(s_i+1)=3$. But $s_i/(s_i+1)\le s_i/2$,
with equality only at one. Hence every pairing in this set
is $-1$. Any five now have Gram $6I-J_5$, of determinant
$6^4$. This contradiction proves the sharp bound.
