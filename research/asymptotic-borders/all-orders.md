# A subpolynomial bound on log determinant loss at every order

Let $D_3(n)$ denote the largest absolute determinant of an $n$-square
matrix over $\mu_3=\{1,\omega,\omega^2\}$. At every sufficiently
large integer $n$,
$$
 0\le\log\frac{n^{n/2}}{D_3(n)}
 \le\exp\left(O\left(\frac{\log n}{\log\log n}\right)\right).
 \tag{1}
$$
In particular $D_3(n)/n^{n/2}\ge \exp(-n^\epsilon)$ for every
fixed $\epsilon>0$ once $n$ is sufficiently large in terms of
$\epsilon$. This short argument uses exact orders and a single border.
The [rectangular construction](uniform-orders.md) improves the
logarithmic loss to $O(1)$ by first building nearly optimal
matrices at every multiple of a fixed integer.

The proof combines the [uniform existence theorem](inflation.md)
with a way to add $d$ rows and columns at a cost $O(d)$ in
log determinant, with no factor $\log n$. Each added row is
chosen together with its corresponding column. For a different
proof of (1) that also controls all singular values of the same
matrix see [the construction by chains](chains.md).

## 1. A correlated border for any ternary weighing matrix

Suppose $W$ has order $N$, entries in $\{0\}\cup\mu_3$, and
$WW^*=sI$ with $s>0$. For $0\le d\le N$ one has
$$
 D_3(N+d)\ \ge\
 s^{N/2}\,\frac{(N)_d}{(8s)^{d/2}},\qquad
 (N)_d=N(N-1)\cdots(N-d+1).
 \tag{2}
$$

Choose a column $b$ with independent uniform entries in $\mu_3$.
Choose a row $c$ with $c_j$ maximizing
$\operatorname{Re}\big(c_j(W^*b)_j\big)$ among third roots.
Break ties uniformly, using randomness independent of $b$.
Then
$$
 \mathbb E[bc]=\alpha W,\qquad
 \alpha=\frac1s\mathbb E\max_{\xi\in\mu_3}\operatorname{Re}(\xi S),
$$
where $S$ is the sum of $s$ independent uniform third roots.
Indeed on a zero position $W_{ij}$, $b_i$ is independent of $c_j$.
On the support of column $j$, the terms $\bar W_{ij} b_i$ are
exchangeable. The expectation of each term times $c_j$ is
$\mathbb E[S c_j]/s$, real by conjugation symmetry.
Here $S$ denotes the actual sum in column $j$ in this calculation.

The maximum real part is at least $|S|/2$.
Expanding by independence gives $\mathbb E|S|^2=s$ and
$\mathbb E|S|^4=2s^2-s$, since the two ordinary factors must
pair with the conjugate factors. Hölder's inequality gives
$$
 \mathbb E |S|
 \ge \frac{(\mathbb E |S|^2)^{3/2}}{(\mathbb E |S|^4)^{1/2}}
 \ge\sqrt{s/2},\qquad \alpha\ge1/\sqrt{8s}.
$$

Take $d$ independent copies of the **pair** $(b,c)$, forming
the columns of $B$ and the corresponding rows of $C$. Then
$$
 \mathbb E\det(CW^{-1}B)=\alpha^d (N)_d . \tag{3}
$$
To see this expand the determinant by permutations. Each cycle
of length $l$ gives the factor
$\operatorname{tr}((W^{-1}\mathbb E[bc])^l)=N\alpha^l$
by independence between pairs. The signed sum of $N^{\#\text{cycles}}$
is $(N)_d$, since inserting a new index creates a singleton of
weight $N$ or inserts it into any existing position with reversed
sign.

The matrix with block rows $(W,B)$ and $(C,0)$ has determinant
$(-1)^d\det(W)\det(CW^{-1}B)$. Fill **all** its zeros independently
with uniform third roots after sampling its border. This preserves
its conditional expected determinant by multilinearity.
Some ternary outcome therefore has absolute determinant at least
the modulus of the original expectation. Since $|\det W|=s^{N/2}$,
(3) proves (2).

## 2. Using an exact core

Take the largest order $N\le n$ with a ternary Hadamard matrix.
The [spacing bound](inflation.md) gives
$$
 d=n-N\le\exp\left(O\left(\frac{\log n}{\log\log n}\right)\right)=n^{o(1)}.
$$
In particular $d\le N$ for large $n$. Apply (2) with $s=N$ to get
$$
 \frac{D_3(n)}{n^{n/2}}
 \ge \left(\frac{N}{n}\right)^{N/2}
 \left(\frac{N-d+1}{\sqrt{8Nn}}\right)^d
 \ge \exp(-O(d)).
$$
The first factor uses $\log(n/N)\le d/N$. The base of the
second factor tends to $1/\sqrt8$. This proves (1).
For comparison, keeping the core intact costs a nonvanishing
fraction already at fixed positive $d$ by the
[Schur complement bound](fixed-core.md). The
[affine plane constructions](README.md) rebuild the core to
make that loss tend to zero along particular obstructed orders.
