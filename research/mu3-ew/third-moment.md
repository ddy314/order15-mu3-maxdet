# A cubic-moment bound for the determinant

**Theorem.** For an order-51 matrix $H$ over the third roots of unity,

$$ \frac{|\det H|}{51^{51/2}}<0.945. $$

We use the energy bounds in the [overview](README.md).
Energy $Q\ge351$ alone gives only $0.95026$ from the
[paper's determinant envelope](../../paper/paper.tex). The point
of the third moment is to account for how many triangles the
ordinary supports can carry and for the concentration of energy
in the exceptional links.

## 1. The moment inequality

Let $A=HH^*-nI$, $Q=\operatorname{tr}(A^2)/2$ and $C=\operatorname{tr}(A^3)$.
For $Q>0$ and $H$ invertible we have

$$
-\log\frac{|\det H|^2}{n^n}
\ge \frac{Q/n^2}{1+C/(3nQ)} . \tag{1}
$$

Indeed let $x_i$ be the eigenvalues of $A/n$. Then $\sum x_i=0$
and $x_i>-1$. Sum
$x_i-\log(1+x_i)=x_i^2\int_0^1 z/(1+zx_i)\,dz$.
Take the average of $1/(1+zx_i)$ with respect to the product
of weights proportional to $x_i^2$ and density $2z$ on $[0,1]$.
Convexity gives (1), since the average of $zx_i$ is $C/(3nQ)$.
Singular matrices already satisfy the theorem.

For $n=51$ it suffices that the right side exceed $0.1134$, since
$(1+0.1134+0.1134^2/2+0.1134^3/6)(0.945)^2>1$.
For $Q\ge396$ the decreasing envelope of §3.1 of the paper already
suffices. Indeed $t=\sqrt{2Q/(51\cdot50)}>0.5573$ and

$$ (1-0.5573/51)^{50}(1+50\cdot0.5573/51)<0.945^2. $$

In the rest of the proof $Q<396$.

## 2. Mixed colours

If $Q\le375$, the [matching theorem](one-exception.md) gives squared
determinant at most $48^{25}54^{24}\cdot2604$, below $0.945^2\,51^{51}$.
Otherwise $378\le Q\le393$ by divisibility by three.
On a mixed side there are at most two exceptions, since three or
more would cost at least 432. Use that side for $A$. We show

$$ C\le16200+130(Q-378). \tag{2} $$

This implies the target in (1). In fact
$153Q^2/(2601\cdot0.1134)-153Q$ exceeds 16200 at 378 and has
derivative greater than 230 thereafter.

**One exception.** Write the ordinary block as $3T$ and the
exceptional link column as $(1-\omega)a$. Put
$m=(Q-150)/9\in\{26,27\}$ by the colour congruences. Write
$e=\operatorname{tr}(T^2)/2$ and $|a_i|^2=1+b_i$. Then
$b_i\ge0$ and $B=\sum b_i=3(m-e)$. Block multiplication gives

$$ C/27=\operatorname{tr}(T^3)+a^*Ta. $$

The first term is at most $(2e)^{3/2}$ by the eigenvalues.
By Cauchy–Schwarz on the ordered edges, the second is at most

$$
\sqrt{2e}\sqrt{2e+2eB+B^2}\le\sqrt{2e}(e+B+1).
$$

Here the graph has at most $e$ edges and maximum degree at most $e$,
so $\sum_{i\sim j}(1+b_i)(1+b_j)\le2e+2eB+B^2$ on ordered pairs.
Thus $C\le27\sqrt{2m}(3m+1)<16300$, proving (2) since $Q\ge384$.

**Two exceptions.** Write the diagonal blocks of $A$ as $M,N$
of sizes 49 and 2, and the link block as $U$. Put $L=\|U\|_F^2\ge294$,
$E=Q-L$, $a=\operatorname{tr}(N^2)/2$. Then $\operatorname{tr}(N^3)=0$
and $\|N\|_{\rm op}=\sqrt a$. Block multiplication again gives

$$
\begin{aligned}
C&\le (2E)^{3/2}+3L(\sqrt{2(E-a)}+\sqrt a)\\
 &\le (2E)^{3/2}+3(Q-E)\sqrt{3E}.
\end{aligned}
$$

The latter is increasing for $0\le E\le Q-294<Q/3$. Substitute
$E=Q-294$ to get $(2E)^{3/2}+882\sqrt{3E}$. This function is
less than 16200 at $E=84$ and its derivative is at most
$3\sqrt{198}+1323/\sqrt{252}<130$ for $84\le E\le99$.
This proves (2).

## 3. Charging weighted triangles in a pure Gram

Suppose both sides are pure, so $A=3T$, where $T$ is Hermitian
with zero diagonal and Eisenstein entries. Put $q=Q/9$, so
$39\le q\le43$. Let $v$ be the larger of the active vertex counts
on the two sides and take $T$ on this side. For $v\le15$, the
projection onto the complement of the isolated columns gives
$\operatorname{rank}T\le v^2/51<5$. Apply the same determinant
envelope just to four eigenvalues of $I+T/17$, padding the nontrivial
ones with ones. Their sum is four and the squared deviations sum to
$2q/17^2$. Thus the squared normalized determinant is at most
$(1-y)^3(1+3y)$ for $y=\sqrt{78/12}/17>0.1499$. This is below
$0.945^2$ by substituting $0.1499$.

For $v\ge16$ use the following lower bounds $d$ for the **support**
degrees on the active vertices.

| $v$ | $d$ |
|---|---:|
| $51$ | 1 |
| $26$ to $50$ | 2 |
| $19$ to $25$ | 3 |
| $16$ to $18$ | 4 |

Indeed the projection bound gives degree at least $51/v$. For the
last line, a relation on three coordinates among at least 33 isolated
columns is impossible by the [two phase classes](small-support.md)
in §1 of the small-support proof. That argument requires only the
projection and the number of isolated columns, irrespective of $q$.

We give the weight estimate in general. Write $w_{ij}=|T_{ij}|^2$
and let $d_i=\sum_jw_{ij}$ be the weighted degrees. Put
$D=2q-dv$. Then

$$
\operatorname{tr}(T^3)\le
\frac{3}{2\sqrt2}\left[
(d-1)2q+\frac{D^2+2q+(d+\sqrt{2q})D}{4}\right]. \tag{3}
$$

To see this, order the vertices by increasing weighted degree, breaking
ties arbitrarily. On a triangle $i<j<k$ set $a=w_{ij},b=w_{ik},c=w_{jk}$.
Its absolute contribution to the trace is at most $6\sqrt{abc}$.
In the ordered edge sum

$$ W=\sum_{i\sim j} w_{ij}(\min(d_i,d_j)-w_{ij}) $$

the triangle accounts for $2(2ab+ac)$, expanding each summand using
the other edges at its earlier endpoint. The remaining terms are
nonnegative. Since $a\ge1$ and $2b+c\ge2\sqrt{2bc}$, the trace
is at most $3W/(2\sqrt2)$.

Set $x_i=d_i-d$ on the active vertices, so $\sum x_i=D$, and
$y_{ij}=\min(x_i,x_j)$. Completing a square gives

$$ W\le (d-1)2q+\tfrac14\sum_{i\sim j}(1+y_{ij})^2. $$

On these ordered edges $\sum1\le2q$ and
$\sum y_{ij}^2\le\sum_{i\ne j}x_ix_j=D^2-\sum x_i^2$.
There are two useful estimates for the linear term,

$$
\sum y_{ij}\le\sqrt{2q}\,D,\qquad
\sum y_{ij}\le\sum d_ix_i=dD+\sum x_i^2.
$$

Adding them cancels $\sum x_i^2$ in the squared sum and proves (3).

For clarity, the following strict upper bounds for (3) use just
$v=51,26,19,16$ in the four rows respectively, since its right side
decreases in $v$ for fixed $q,d$. Replace $\sqrt{2q}$ by 10 and
$3/(2\sqrt2)$ by $1.061$.

| $q$ | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|
| Upper bound | 376 | 411 | 448 | 487 | 529 |

As $C=27\operatorname{tr}(T^3)$, (1) gives a lower bound
$q/[289(1+\operatorname{tr}(T^3)/(51q))]$ for the log loss.
Each entry above is below $51q^2/(289\cdot0.1134)-51q$,
as required. This proves the theorem.
