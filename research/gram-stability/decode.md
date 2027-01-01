# Exact correction to half the order by linear programming

Write $\mathcal H_n=\mathrm{BH}(n,3)$, with its entries in
$\mu_3=\{1,\omega,\omega^2\}$. Work in fixed coordinates. The
target can be any matrix in the set, including any equivalent copy.
No list of exact matrices is needed.

**Theorem.** There is a deterministic polynomial-time algorithm with
the following guarantee. Given a ternary array $X$ of order $n$ with
$e$ erased entries, it either recovers the unique $H\in\mathcal H_n$
satisfying
$$
                 2t+e<n
$$
or certifies that no such $H$ exists. Here $t$ is the number of
disagreements at the nonerased positions. Neither $t$ nor a pattern
of possible errors needs to be supplied.

The threshold for guaranteed unique recovery is sharp. Whenever
$\mathcal H_n$ is nonempty, multiply one whole row by $\omega$.
Erase $e$ positions in that row, $0\le e\le n$, and divide the
remaining $n-e$ positions as evenly as possible between the two
versions. Both exact matrices are within
$\lceil(n-e)/2\rceil$ errors of this input. In particular at even
orders there are ties at exactly $n/2$ errors without erasures.
The minimum nonzero distance is $n$ by the
[distance theorem](second-distance.md).

## The coordinate test

If $e\ge n$ the strict inequality is impossible. Otherwise use
the following procedure.

Let $\mathcal T=\operatorname{conv}\mu_3$. On the complex plane let
$h$ be the norm with unit ball
$$
 \mathcal T-\mathcal T
    =\operatorname{conv}\{\rho-\sigma:\rho,\sigma\in\mu_3\}.
$$
The six nonzero differences are its vertices. Thus distinct third
roots are at distance one, and multiplication by any third root
is an isometry. Multiplication by any element of $\mathcal T$ is a
contraction by convexity. Also $\mathcal T$ is closed under
multiplication and conjugation.

Fix an entry $(i,j)$ to decode, and a proposed value
$\rho\in\mu_3$. Take variables $u\in\mathcal T^n$ with $u_j=\rho$
and one independent variable $v_{kb}\in\mathcal T$ per erased
position $(k,b)$. Form the row vector $w$ given by
$$
 w_k=
 \sum_{b:(k,b)\ {\rm known}}u_b\overline{X_{kb}}
 +\sum_{b:(k,b)\ {\rm erased}}v_{kb}
 -n\,\mathbf1_{k=i}.
$$
Compute the minimum of $\sum_k h(w_k)$ over these variables.
This is a rational linear program. Use coordinates $x+y\omega$,
where the three vertices are $(1,0),(0,1),(-1,-1)$.
Multiplication by a fixed third root has integer coefficients.
To bound $h(w_k)$ by $s_k$ write $w_k$ as a nonnegative linear
combination of the six differences with coefficient sum at most
$s_k$ and minimize $\sum s_k$. There are $3n^2$ such programs
of polynomial size. Only comparison of the optimum with
$(n-e)/2$ is needed.

To prove the test, suppose $H$ is an exact matrix with $t$ errors.
For the correct symbol choose $u=H_{i,:}$ and
$v_{kb}=u_b\overline{H_{kb}}$. Orthogonality makes the objective
at most $t$.

For any incorrect symbol and any feasible $u,v$, consider the
hypothetical row vector $w^0=uH^*-n e_i^T$. Then
$$
                 w^0H=n(u-H_{i,:}).
$$
In column $j$ the right hand side has norm $n$, whence
$\sum_k h(w^0_k)\ge n$ by the triangle inequality. Each erroneous
known entry changes this sum by at most one, by contraction of
multiplication by $u_b$. At each erasure the two possible
contributions $v_{kb}$ and $u_b\overline{H_{kb}}$ both lie in
$\mathcal T$, so again the cost is at most one. Therefore the
objective for the incorrect symbol is at least $n-t-e$.

Under $2t+e<n$ exactly one symbol lies below the threshold at
each coordinate. Use these symbols and verify both exact
orthogonality and the error count. If a coordinate fails the
uniqueness test or verification fails, the preceding proof
certifies that there was no matrix in the promised ball.

## A certified alternative for small Gram error

Now there are no erasures. Let $Q(X)=\frac12\|XX^*-nI\|_F^2$,
$q=Q(X)/n^2<3/4$, and put
$$
 b(q)=\frac{1-\sqrt{1-4q/3}}2 .
$$
The algorithm either gives a nearest exact matrix and the exact
distance $t\le nb(q)$, or proves that **every** exact matrix has
distance at least $n(1-b(q))$. Indeed
[the energy profile](paths.md) gives
$q\ge3(t/n)(1-t/n)$ at the distance to each exact matrix.
Since $b(q)<1/2$, the first interval is precisely the one
detected by the algorithm. The upper bound on the first interval
is attained by partial phase changes on one row.

For $q=o(1)$ the successful case satisfies
$$
                 t=\frac{Q(X)}{3n}(1+O(q)).
$$
In fact $t=O(nq)$, and the [energy expansion](separation.md)
at the recovered exact matrix gives $Q(X)=3nt+O(t^2)$,
since each of the $t^2$ rectangle terms is bounded absolutely.
In the unsuccessful case the lower bound is
$n-\frac{Q(X)}{3n}(1+O(q))$. These alternatives apply equally
when $|\det X|/n^{n/2}\to1$, by the log loss identity in the
same reference. The [far examples](far.md) show that the
unsuccessful case occurs even at exact orders and linear energy.
