# A sharp determinant bound from the weighted degrees

Let $G$ be Hermitian positive semidefinite of order $v$ with
diagonal one. Join distinct vertices $i,j$ when $G_{ij}\ne0$.
Take **any** $0<a<1$ such that $|G_{ij}|\ge a$ on every edge.
Put
$$
 T=(G-I)/a,\qquad w_{ij}=|T_{ij}|,\qquad
 d_i=\sum_j w_{ij}^2 .
$$
These degrees need not be integers. They count the full squared
modulus of each entry in units of the minimum allowed square.

**Theorem.** One has
$$
 \det G\le \prod_{i=1}^v
 \left((1+a d_i)(1-a)^{d_i}\right)^{1/(d_i+1)}.                 \tag{1}
$$
Equality holds exactly for disjoint unions of cliques, allowing
singletons, with edge entries $a$ after conjugation by a diagonal
unitary. If every $d_i\ge d\ge0$, then
$$
 \det G\le \left((1+ad)(1-a)^d\right)^{v/(d+1)}.                \tag{2}
$$
Equality in (2) requires in addition that every clique have size
$d+1$. In particular the same upper bounds apply if ordinary
degrees are used throughout, since $w_{ij}\ge1$ on edges.

For example, a complete graph gives the equicorrelation bound.
For $d=1$ the extremal blocks are pairs, and for $d=2$ they are
positive triangles. Section 3 quantifies the loss caused by large
entries, missing edges in a triangle and inconsistent phases.

## 1. The inverse at a single vertex

Assume $G$ is positive definite. For $0<s\le a$ set
$$
 M=I+sT,\qquad
 g_i=1+(d_i-1)s,\quad r_i=\frac{s^2 d_i}{g_i},\quad
 t_i=\frac1{1-r_i}=\frac{g_i}{(1-s)(1+s d_i)}.
$$
At fixed $s$, $t_i$ is increasing in $d_i$. On a clique of
size $d_i+1$ with all edge entries one in $T$, the diagonal
entry of $M^{-1}$ at $i$ is precisely $t_i$.

Delete vertex $i$ to form $M^{(i)}$ and write $b_i$ for column
$i$ of $M$ with its diagonal entry deleted. By the Schur complement,
$$
 (M^{-1})_{ii}=(1-\rho_i)^{-1},\qquad
 \rho_i=b_i^*(M^{(i)})^{-1}b_i\in[0,1).
$$
We claim that
$$
 \rho_i\ge \sum_{j\sim i}\frac{s^2 w_{ji}^2}{g_j}.             \tag{3}
$$
The denominator here uses the degree at the **other** endpoint.

Indeed for any vector $z$ indexed by the remaining vertices,
$$
 \rho_i\ge 2\operatorname{Re}(z^*b_i)-z^*M^{(i)}z
$$
by completing the square. Use $z_j=sT_{ji}/g_j$. On writing
$u_{jl}=T_{jl}/w_{jl}$ on edges, the quadratic form is
$$
 \sum_{j\ne i}\left(1+s\sum_{l\ne i}w_{jl}\right)|z_j|^2
 -s\sum_{\substack{\{j,l\}\text{ edge}\\j,l\ne i}}
 w_{jl}|z_j-u_{jl}z_l|^2 .                                    \tag{4}
$$
Where $z_j\ne0$ one has
$\sum_{l\ne i}w_{jl}\le d_j-w_{ji}^2\le d_j-1$. Thus the first
sum is at most $\sum_{j\ne i}g_j|z_j|^2=z^*b_i$, proving (3).

## 2. Summing over the two ends of each edge

The tangent inequality for $x\mapsto(1-x)^{-1}$ at $r_i$ gives
$$
 \operatorname{tr} M^{-1}-\sum_i t_i
 \ge \sum_i t_i^2(\rho_i-r_i)
 \ge s^2\sum_{\{i,j\}\text{ edge}}
 w_{ij}^2(t_i^2-t_j^2)(1/g_j-1/g_i)\ge0 .                     \tag{5}
$$
The middle inequality is exactly (3), pairing the two
orientations. Both $t_i$ and $g_i$ increase with the same
degree, so every summand is nonnegative.

Since $\frac{d}{ds}\log\det M=(v-\operatorname{tr}M^{-1})/s$,
integration from zero to $a$ proves (1) with negative log bound
$\sum_i p(d_i)$, where
$$
 p(d)=\int_0^a\frac{sd}{(1-s)(1+sd)}\,ds
     =-\frac{\log((1+ad)(1-a)^d)}{d+1}.
$$
The integrand increases strictly with $d$. This gives (2)
and both statements about using ordinary degrees.

## 3. A quantitative remainder and equality

Suppose there is an edge and put $D=\max_i d_i$. Write $N_2$
for the number of unordered triples spanning exactly two edges.
For a triangle with vertices $i,j,l$ put
$\gamma_{ijl}=\operatorname{Re}(u_{ij}u_{jl}u_{li})$, independent
of the order. Then
$$
 -\log\det G-\sum_i p(d_i)
 \ge \frac{a^3}{3(1+a(D-1))^2}
 \left(\sum_i\sum_{j\sim i}w_{ij}^2(w_{ij}^2-1)
  +2N_2+6\sum_{\text{triangles}}(1-\gamma_{ijl})\right).       \tag{6}
$$

In fact on every ordered edge $ij$ the first sum in (4)
saves at least $s(w_{ji}^2-1)|z_j|^2$ from its upper bound.
In the second sum each induced path of length two contributes
at both choices of $i$ as endpoint. At one of $j,l$ the
corresponding $z$ vanishes and at the other its modulus is
at least $s/(1+a(D-1))$. Each triangle contributes for all
three choices of $i$. Use
$$
 |z_j-u_{jl}z_l|^2\ge2|z_j||z_l|(1-\gamma_{ijl}).
$$
These savings in (3) are multiplied by $t_i^2\ge1$ in (5).
Integration with $ds/s$ proves (6).

Thus equality in (1) forces unit edge weights in $T$ and
every path on three distinct vertices to close to a triangle.
Each component is a clique. The product around every triangle
is one, so making the edges from one chosen vertex positive
by diagonal conjugation makes every other edge of the clique
positive too. Conversely such a clique of size $k+1$ has
eigenvalues $1+ka$ once and $1-a$ with multiplicity $k$ in $G$.
This proves (1) with equality, and strict increase of $p$
gives the equality statement in (2).

## 4. An integral bound retaining all the moduli

One can also work without choosing a threshold. Put
$c_{ij}=|G_{ij}|$ for $i\ne j$ and $c_{ii}=0$. For $0<x\le1$ set
$$
 L_i(x)=\sum_{j\sim i}
 \frac{x^2 c_{ij}^2}{1+x\sum_{l\ne i}c_{jl}} .
$$
For positive definite $G$ one has $0\le L_i(x)<1$ and
$$
 -\log\det G\ge\int_0^1\sum_i\frac{L_i(x)}{1-L_i(x)}\frac{dx}{x}.
 \tag{7}
$$
This recovers at least the bound $\sum_i p(d_i)$ for every
allowed threshold. Indeed at $s=ax$, use
$z_j=sT_{ji}/(1+s\sum_{l\ne i}w_{jl})$ in (4).
It gives $\rho_i\ge L_i(x)$, and $L_i(x)$ still dominates
the right-hand side of (3). The inverse diagonal formula
and integration prove (7). The comparison with (1) follows
by using $L_i(x)$ in place of $\rho_i$ in the tangent argument.

Equality in (7) allows different positive edge weights on
different cliques. These are the only additional possibilities.
Indeed equality requires $z_j=u_{jl}z_l$ on every edge avoiding
$i$ for all $x$, by (4). As before this forces the cliques and
their phase condition. Dividing by $x$ and passing to zero
forces $c_{ji}=c_{li}$ on every triangle. This makes each
clique equimodular. The converse follows on treating each
clique at its own edge modulus.


## 5. One ternary colour

For $3\mid n$, $n\ge6$, restrict $HH^*/n$ to any set of rows
of a ternary matrix with the same exponent sum modulo three.
By the [colour rule](two-exceptions.md) we may use $a=3/n$ in
(1). Each $d_i$ is then the squared off-diagonal row norm of
the corresponding unscaled Gram submatrix divided by nine.
The same holds for columns.

In particular, when the rows have one colour and every
$d_i\ge2$, we have
$$
 Q(H)\ge9n,\qquad
 |\det H|^2\le\big((n+6)(n-3)^2\big)^{n/3}.                   \tag{8}
$$
The first bound sums the degrees and the second follows from
(2). They are attained together at
[infinitely many orders](positive-triangles.md).
The determinant conclusion requires no energy upper bound.
Having at least two nonorthogonal partners at every vertex
suffices. A vertex of ordinary degree one also meets the
hypothesis if its partner has inner product of modulus at
least $3\sqrt2$.

In (8) if the column colouring is also pure, third-root
scalings suffice at equality. Indeed write the two Grams as
$nI+3T,nI+3S$ with $T,S$ over the Eisenstein integers.
Reducing $TH=HS$ modulo $1-\omega$ shows that every row sum
of $T$ has the same residue. On each triangle the unit weights
are $u_i\bar u_j$ with $u_i\in\pm\mu_3$. The three residues
$s_i=\pm1$ must have $s_i\sum_j s_j-1$ constant modulo three.
This forces the three signs to agree.
