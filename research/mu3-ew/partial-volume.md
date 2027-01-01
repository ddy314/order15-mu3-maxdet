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
 3^{k-1} P(n)\le
 \begin{cases}
 (k+1)^{k-1}&3\nmid k,\\
 k^k&3\mid k.
 \end{cases}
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
inequality on a positive principal minor, this proves the bound with $k^k$
for every $k$. The asymptotic assertion follows on taking logarithms.

For $1\le k\le4$ one has $k^k/3^{k-1}<17$. If $k=5$ and
$P(n)\ge17$ the positive minors in (1) are at least
$3^4\cdot17=1377$. The geometric bound excludes this.

## 2. Why the simplex replaces the orthogonal basis

The columns represented by $R$ form a tight frame in dimension
$k$. If $3\nmid k$ then $R_{ij}\equiv k\bmod\pi$ precludes
an orthogonal splitting. For $k\ge2$ the
[connected volume theorem](connected-volume.md) gives
$$
 \min_{\substack{|I|=k\\\det R_I>0}}\det R_I\le(k+1)^{k-1}.    \tag{2}
$$
For $k=1$ this holds directly. Together with §1 this proves
the theorem. More generally, if the frame splits into orthogonal
components of dimensions $k_1,\ldots,k_b$ with no further
splitting, the right side in (2) becomes
$$
             k^k\prod_{i=1}^b\frac{(k_i+1)^{k_i-1}}{k_i^{k_i}}.
$$
Every $nk_i/k$ must be an integer. If there is more than one
component, then all $c_j$ in §1 agree modulo three, by comparing
across components. In this case $R$ is divisible by three
entrywise and the lower bound on a positive minor at odd order
improves to $3^kP(n)$.

## 3. Recognizing the limiting configuration

Suppose $3\nmid k$, $k\ge2$. Either the minimum in (2) is
at most $0.97(k+1)^{k-1}$ or equality holds in (2).
Indeed the entries have integer squared moduli, so this is
[the rigidity statement in §5](connected-volume.md).

In the latter case, after multiplying columns by third roots
and permuting them one has
$$
              R=((k+1)I_{k+1}-J_{k+1})\otimes J_l,
                 \qquad n=(k+1)l.                              \tag{3}
$$
To see this, the equality statement for tight frames first gives
(3) up to arbitrary phases. Each inner product between different
lines is then an Eisenstein unit. Divisibility of
$(k+1)^{k-1}$ by $3^{k-1}$ forces $k\equiv2\bmod3$.
Thus each such unit is $-1\bmod\pi$, hence a negative third
root. Fixing the reference phase on one line recovers third-root
phases on all other lines, and a second reference then does the
same on the first. This proves (3).

If $n$ is odd then $k$ is even and $l$ is an Eisenstein norm.
In fact (1) shows that the inert-prime valuations of
$(k+1)^{k-1}$ and $n$ agree modulo two. Also each row of the
rescaled $B$ has equal sums on the $k+1$ groups of length $l$,
since $BR=0$. If these common sums are $z_i$, applying
$B^*B=nI-R$ to the all-ones direction gives
$\sum_i|z_i|^2=l^2$. When $3\nmid l$ no $z_i$ vanishes, so
$l^2\ge (k+1)l-k$. Hence either $l=1$ or $l\ge k$.

The geometry also identifies the completion problem in (3).
The missing orthogonal space consists of the block constants
whose values sum to zero. Consequently $B$ extends to a ternary
Hadamard matrix exactly when there is a ternary Hadamard matrix
of order $k+1$. Repeating each coordinate of its noninitial rows
$l$ times gives the missing rows after normalizing its first row
to ones. Conversely every completion must have that form.
