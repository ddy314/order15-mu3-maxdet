# Two conference factors and a correlated border

Let $D_3(n)$ denote the largest absolute determinant of an $n\times n$
matrix over $\mu_3=\{1,\omega,\omega^2\}$. For every $\epsilon>0$
there is a constant $C_\epsilon$ such that, at **every** order,
$$
 \frac{D_3(n)}{n^{n/2}}
 \ge \exp\big(-C_\epsilon n^{15/29+\epsilon}\big).
 \tag{1}
$$
Neither the order nor its prime divisors are restricted.
The proof uses the distribution of primes in almost all short
intervals at one scale and averages over primes at a second scale. The resulting
order approximation works for every target. A separate bordering
argument avoids a logarithmic loss when changing the order.

## 1. An order approximation on either side

Fix $15/29<\theta<1$, and put $P=n^\theta$, $Q=n/P$.
For fixed $a,b\in\{0,1\}$ and either choice of side, there are primes
$p\equiv q\equiv1\pmod3$ with $p\asymp P$, $q\asymp Q$ such that
$$
 (p+a)(q+b)=n+O(P)
$$
on the chosen side, for every sufficiently large $n$.

Our only prime distribution input is
[Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592#page=3).
With the modulus bound there fixed at three, its consequence is
as follows. For fixed sufficiently small $\eta>0$ and $A>0$, if
$2\le h\le x$ and $9x^{1/15+\eta}\le h$, then all but
$O_{\eta,A}(x/(\log x)^A)$ integers $u\in[1,x]$ satisfy
$$
 \sum_{\substack{u<p\le u+h\\p\equiv1\bmod3}}\log p
 \ \ge c_\eta h
$$
for a positive $c_\eta$. Indeed the exceptional pairs of a modulus
and an integer in that theorem include the exceptional starts at
modulus three. In particular $[Q,2Q]$ contains $\gg Q/\log Q$
primes $q\equiv1\bmod3$. Apply the same result with
$x=\lfloor2Q\rfloor$ and $h=\lfloor Q/2\rfloor$, taking any
nonexceptional integer start between $Q$ and $3Q/2$.

For each of these $q$ define
$$
 t_q=\frac n{q+b}-a,\qquad u_q=\lfloor t_q\rfloor,\qquad
 H=\left\lfloor\frac{P}{100Q}\right\rfloor.
$$
We have $H\asymp P^{2-1/\theta}$ and $2-1/\theta>1/15$.
Choose $\eta>0$ smaller than this excess. Then $x=\lceil2P\rceil$,
$h=H$ satisfy the hypotheses for large $n$. The values of $t_q$
are separated by at least
$n/(2Q+1)^2\ge P/(9Q)$. Thus the integer intervals
$[u_q-2H,u_q+2H]$ are disjoint and lie in $[1,x]$.

For approximation from below seek $p\equiv1\bmod3$ in
$(u_q-2H,u_q]$. Failure makes every integer starting point from
$u_q-2H$ through $u_q-H$ exceptional at length $H$.
For approximation from above seek $p\equiv1\bmod3$ in
$(u_q,u_q+2H]$. Failure likewise makes every integer start from
$u_q$ through $u_q+H$ exceptional. If every $q$ failed, there
would be $\gg HQ/\log Q\gg P/\log P$ distinct exceptions,
contradicting the bound with $A=3$. For a successful $q$ the sign
is correct by the floor convention and the error in the product
is at most $(2H+1)(2Q+1)=O(P)$. This proves the approximation.

## 2. Bordering an arbitrary ternary weighing matrix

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

## 3. Applying the two estimates

For a prime $p\equiv1\bmod3$ take a character $\chi$ of order three
on $\mathbb F_p^\times$ and set $\chi(0)=0$. The matrix
$(\chi(x-y))_{x,y\in\mathbb F_p}$ bordered by ones with a zero
corner is a weighing matrix of order $p+1$ and weight $p$.
Indeed finite rows sum to zero before bordering and the inner
product of distinct finite rows is $-1$, since the ratio
$(x-z)/(y-z)$ runs through $\mathbb F_p\setminus\{1\}$
for $z\ne y$. Tensor the two matrices from Section 1 with $a=b=1$,
approximating from below. This gives
$$
 N=(p+1)(q+1)\le n,\quad s=pq,\quad
 d=n-N=O(P),\quad n-s=O(P).
$$
In particular $d\le N$ for large $n$. From (2),
$$
 \frac{D_3(n)}{n^{n/2}}
 \ge \left(\frac{s}{n}\right)^{N/2}
 \left(\frac{N-d+1}{\sqrt{8sn}}\right)^d
 \ge \exp(-O(P)).
$$
The first factor uses $s/n=1-O(P/n)$ and the base of the second
is bounded below by a positive constant. Take
$\theta=15/29+\epsilon$ for small $\epsilon>0$. This proves
(1) after increasing the constant for finitely many orders.
Positivity at every order follows, for example, from multilinearity
by filling the off-diagonal zeros of the identity as above.

A [different use of the same order approximation](flat.md) gives
uniform control of every singular value at every sufficiently large
order. An alternative [construction on edges](edges.md) gives (1) and
stronger singular-value control on a single matrix.
