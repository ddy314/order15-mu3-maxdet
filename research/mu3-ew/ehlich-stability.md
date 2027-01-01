# Stability of the four-block ternary Ehlich bound

Let $G$ be a positive semidefinite Hermitian matrix of order $n$,
with diagonal $n$ and each off-diagonal entry either $-1$ or of
modulus at least two. For a partition $\mathcal P$ put
$$
 C(\mathcal P)=(n-2)I-J+3\bigoplus_{P\in\mathcal P}J_P ,
$$
where $J_P$ denotes the matrix of ones on the indicated part.
A partition is balanced if its part sizes differ by at most one.

**Theorem.** As $n\to\infty$, the following conditions are
equivalent.
$$
 \frac{\det G}{n^n}\longrightarrow\frac{1029}{256e^2},
 \qquad
 \min_{\mathcal P}\frac{\|G-C(\mathcal P)\|_F}{n}\longrightarrow0,
 \tag{1}
$$
where the minimum is over balanced four-part partitions.
No phase adjustment is needed in this continuous class.
For ternary factors the theorem applies on both sides after
the usual phase normalization. Section 6 describes the resulting
action on block sums. The [finite gap estimate](ehlich-modulus.md)
gives the sharp exponents in (1), and the
[isolation theorem](ehlich-isolation.md) uses both Grams to
exclude any nonzero logarithmic gap of order $o(1/n)$.

We use the [continuous finite-order bound](ehlich.md), including its trace estimate in Section 2.
All limits below are along sequences with the determinant limit
in (1), except when proving the converse.

## 1. Weighted copies and the first variation

Write $L=\log(1029/256)$ and introduce
$$
 A=G-(n-2)I,\qquad K=A/n,\qquad R=(I+K)^{-1}.
$$
Thus $A$ has diagonal two. An observation used throughout is
that for every such array of allowed entries, and every probability
vector $w$ for which the matrix inside the determinant is positive
definite,
$$
 f_A(w)=\log\det(I+\sqrt{D_w}A\sqrt{D_w})\le L,\qquad
 D_w=\operatorname{diag}(w).                                   \tag{2}
$$
Indeed first take rational weights and replace index $i$ by $Nw_i$
copies with the corresponding entries of $A$, including twos
between copies. Add $(N-2)I$ to this enlarged array. The normalized
Gram on the space of group constants is
$(1-2/N)I+\sqrt{D_w}A\sqrt{D_w}$, omitting zero weights. On the
orthogonal complement it is $(1-2/N)I$. It is positive definite for
all sufficiently large multiples $N$ of a common denominator. The
normalized determinant tends to $\exp(f_A(w)-2)$, so the continuous
bound gives (2). Continuity deals with real weights.

Here are the spectral estimates needed to apply (2) close to
equality. If $1+x_i$ are the eigenvalues of $G/n$, then
$$
 \sum_i (x_i-\log(1+x_i))\to 2-L<2-\log4,\qquad
 \sum_i x_i^2\ge (n-1)/n .
$$
The argument for (5) in [the finite bound](ehlich.md) therefore gives
$x_i>-7/10$ and $\operatorname{tr}((G/n)^{-1})-n$ bounded above by
a fixed number less than two, for all sufficiently large $n$.
The first sum bounds the $x_i$ above as well and hence
$\sum x_i^2=O(1)$. In particular $K$ has bounded Frobenius norm
and $R$ has spectrum in a fixed compact subinterval of $(0,\infty)$.
Writing $u$ for the uniform probability vector, we obtain
$$
 f_A(u)=\log\det(G/n)+2+o(1)=L+o(1).
$$
In fact the shift $2I/n$ changes the logarithm by
$(2/n)\operatorname{tr}((G/n)^{-1})+O(1/n)$.

Define the Hermitian matrices
$$
 P=ARA/n,\qquad B=A-P=RA,\qquad p_i=P_{ii}.
$$
The matrix $P$ is positive semidefinite. Its average diagonal
$\bar p=\operatorname{tr}(K^2R)$ differs by $o(1)$ from
$\sum_i x_i^2/(1+x_i)=\operatorname{tr}((G/n)^{-1})-n$.
Indeed shifting $x_i$ by $2/n$ in $x_i^2/(1+x_i)$ costs in total
$O((1+\sum |x_i|)/n)=o(1)$. Also
$x^2/(1+x)\ge x-\log(1+x)$ for $x>-1$. Pass to a subsequence with
$$
 \bar p\to c,\qquad 1/2<c<2 .                                   \tag{3}
$$
It suffices to prove the assertion on every such subsequence.

For a real direction $h$ of sum zero the determinant ratio
at $u+th$ is $\det(I+tBD_h)$ by the determinant product identity.
Thus
$$
 f_A(u+th)-f_A(u)
 =t\sum_i h_i(2-p_i)
 -\frac{t^2}{2}\sum_{i,j} h_i h_j |B_{ij}|^2+O(t^3).            \tag{4}
$$
Initially take $|h_i|\le 2/n$. The expansion is uniform for
small $t$, since $\|BD_h\|_F=O(1)$ and
$|\operatorname{tr}X^k|\le\|X\|_F^k$ for $k\ge2$. The determinant
does not vanish along this short interval, so positivity persists.
For $h_i=(\operatorname{sgn}(\bar p-p_i)-a)/n$, with $a$ the
average sign, the first derivative is $n^{-1}\sum|p_i-\bar p|$.
Use (2), first taking $n\to\infty$ and then $t\downarrow0$.
It follows that
$$
                   \frac1n\sum_i |p_i-c|=o(1).                 \tag{5}
$$

## 2. Reducing to bounded entries

The bounds on $R$ show that $p_i$ is comparable, uniformly, to
$n^{-1}\sum_j |A_{ij}|^2$. Hence the rows with $p_i>3$ have
total squared norm $o(n^2)$ by (5).

Among pairs with both $p_i,p_j\le3$, set $\Delta_{ij}=-A_{ij}$
if $|A_{ij}|>6$ and zero otherwise. Set all other entries of
$\Delta$ to zero. For small positive $t$ the array $A+t\Delta$
keeps every off-diagonal entry in the allowed set and $I+(A+t\Delta)/n$
is positive definite, uniformly by the Frobenius bound on $K$.
The derivative of its log determinant at zero is
$$
 -\frac1{n^2}\operatorname{tr}(B\Delta)
 \ge\frac12\|\Delta/n\|_F^2.
$$
Here $R=I-B/n$, $\operatorname{tr}\Delta=0$ and
$|P_{ij}|\le\sqrt{p_i p_j}\le3$ on the changed entries. The
absolute second derivative is $O(\|\Delta/n\|_F^2)$ on this
interval by the inverse norm bound. Applying (2) at a sufficiently
small fixed $t>0$ gives $\|\Delta\|_F=o(n)$.

Replace every off-diagonal entry of modulus greater than six
by $-1$. This changes $A$ by $o(n)$ in Frobenius norm.
It preserves $f_A(u)=L+o(1)$, since the normalized perturbation
has zero trace and Frobenius norm $o(1)$, and along it the inverse
differs from $I$ by bounded Frobenius norm. It also preserves
(3) and (5). For instance
$$
 \|K'R'K'-KRK\|_1=o(1)
$$
in trace norm by expanding the difference, since $K'-K=o(1)$ in
Frobenius norm and $R'-R=o(1)$ in operator norm. The sum of
absolute diagonal entries is bounded by the trace norm.
From here on we use the same letters for the bounded array and
its associated matrices. In particular $P,B$ have uniformly
bounded entries.

## 3. Two local consequences of near optimality

The first consequence uses weights only. Put $b=2-c$.
For subsets $S,T$ of size at least $\gamma n$, with $\gamma>0$
fixed, we claim
$$
 \operatorname{Avg}_{i\in S,j\in T}|B_{ij}|^2\le b^2+o(1)
 \tag{6}
$$
uniformly in the subsets. Let $u_T$ denote the uniform probability
on $T$. In (4) use $h=e_i-u_T$ with $i\in S$. For $0\le t\le\gamma$
the weights are nonnegative. The expansion is still uniform near
zero, now because the entries of $B$ are bounded and
$\|h\|_1\le2$. More explicitly the traces of $(BD_h)^k$ equal
those of
$(\sqrt{D_{|h|}}B\sqrt{D_{|h|}}D_{\operatorname{sgn}h})^k$,
whose underlying matrix has bounded Frobenius norm. The same
identity for determinants ensures positivity by continuation.

Average over $i\in S$. By (5) the linear term is $o(1)t$, and
the average of $|B_{ii}|^2$ over $S$ tends to $b^2$.
By (2) the averaged quadratic form in (4) is at least $-o(1)$,
taking $n\to\infty$ and then $t\downarrow0$. Thus
$$
 2\operatorname{Avg}_{S\times T}|B_{ij}|^2
 \le b^2+\operatorname{Avg}_{T\times T}|B_{ij}|^2+o(1).
$$
First use $S=T$, then arbitrary $S$, proving (6).

The second consequence uses changes of entries. Let
$$
 d(z)=\min\{|1+z|^2,(2-|z|)_+^2\},
$$
the squared distance to the allowed off-diagonal set. Then
$$
 \frac1{n^2}\sum_{i\ne j}\big(|B_{ij}|^2-d(P_{ij})\big)=o(1).
 \tag{7}
$$
Each summand is nonnegative. To prove this, let $D$ have zero
diagonal and be the Hermitian array of changes that would move
each $A_{ij}$ to a nearest allowed value to $P_{ij}$. Make
choices for $i<j$ first. The entries of $D$ are uniformly bounded.

Choose a uniform sample of $\lfloor\theta\binom n2\rfloor$
unordered pairs, for a small fixed $\theta>0$, and let $Z$ equal
$D$ on those pairs and zero elsewhere. Since
$\|Z/n\|_F=O(\sqrt\theta)$ for every sample, positivity holds
and the log determinant change is
$$
 -\frac1{n^2}\operatorname{tr}(BZ)
 -\frac1{2n^2}\operatorname{tr}(RZRZ)+O(\theta^{3/2}).
$$
For clarity, write $D=\sum_e D_e$, separating unordered pairs.
The probability of one pair is $\theta+O(n^{-2})$ and of two
distinct specified pairs is $O(\theta^2)$, the same for all
such pairs. We have
$$
 \operatorname{tr}(RD_eRD_e)
   =(1+O(1/n))\|D_e\|_F^2,\qquad
 \operatorname{tr}(RDRD)=O(n^2).
$$
The first equality follows on the two coordinates from $R=I-B/n$.
Subtracting the same-pair sum from the second trace bounds the
sum over distinct pairs, including its signs. Hence
$$
 n^{-2}\mathbb E\operatorname{tr}(RZRZ)
 =\theta\|D/n\|_F^2+O(\theta^2)+o(1).
$$
The expected change is therefore
$$
 \frac{\theta}{2n^2}\sum_{i\ne j}
 \big(|B_{ij}|^2-|B_{ij}+D_{ij}|^2\big)
 +O(\theta^{3/2})+o(1).
$$
It is at most $o(1)$ by (2). Taking $n\to\infty$ and then
$\theta\downarrow0$ proves (7).

## 4. From rectangle averages to cliques

We first upgrade (6) to
$$
 \frac1{n^2}\sum_{i,j} (|B_{ij}|^2-b^2)_+=o(1).                \tag{8}
$$
Here the point of (7) is that $d(P_{ij})$ can be approximated
in mean by a matrix constant on the blocks of a bounded-size
partition. Indeed $P$ is positive semidefinite of trace $O(n)$.
Keeping the largest $k$ eigenvalues gives Frobenius error
$O(n/\sqrt k)$, since the next eigenvalue is $O(n/k)$.
The truncated matrix is a Gram matrix of vectors in $\mathbb C^k$
with bounded norms, by the bound on $P_{ii}$. Grouping those
vectors by a finite net and using uniform continuity of $d$
gives the asserted approximation, with the number of parts
depending only on the desired mean error. By (7) it also
approximates $|B_{ij}|^2$ in mean absolute error.

For any fixed such partition complexity, omit parts smaller
than $\gamma n$. Their total proportion is bounded by $\gamma$
times the complexity. On all other rectangles (6) applies.
Replacing $|B_{ij}|^2$ by its own average on each rectangle
costs at most twice the mean error of the block approximation.
This proves (8) by taking first the limit in $n$, then letting
$\gamma$ and the approximation error tend to zero in that order.

Call a pair large when $|A_{ij}|\ge2$. By (5) and (8), on all
but $o(n^2)$ large pairs we have, with uniform vanishing errors,
$$
 2\le |A_{ij}|\le |P_{ij}|+|B_{ij}|
 \le \sqrt{p_i p_j}+b+o(1)=2+o(1).
$$
Thus $|P_{ij}|=c+o(1)$ and $|A_{ij}|=2+o(1)$ there. Since
$c>0$ and $b>0$, equality in the triangle inequality in the
limit also gives $A_{ij}=2\lambda_{ij}+o(1)$ where
$\lambda_{ij}=P_{ij}/|P_{ij}|$. By the formula for $P$,
$$
 \frac1n\|(A_{i,\cdot}-\lambda_{ij}A_{j,\cdot})R^{1/2}\|^2
      =p_i+p_j-2|P_{ij}|=o(1).
$$
As $R$ is uniformly bounded below, the unweighted squared
row distance is $o(n)$. The uniform exceptions here and below
can be obtained by choosing thresholds tending to zero slowly
in the mean estimates.

In the graph of large pairs, the neighbourhoods of such a pair
differ at $o(n)$ indices, since a discrepancy in the moduli
costs at least one in squared distance. Hence the number of
induced paths on three vertices is $o(n^3)$. It follows that
changing $o(n^2)$ pairs gives disjoint cliques. Here is a direct
proof. If the path count is at most $\epsilon^3 n^3$, first
isolate vertices in more than $\epsilon^2n^2$ paths, at cost
at most $3\epsilon n^2$ pairs. In the remaining induced graph,
take any vertex of degree at least $\epsilon n$, make its closed
neighbourhood a clique and remove all edges from it to the
remaining vertices. Each edit corresponds to a distinct induced
path containing the chosen vertex. Set this clique aside and
repeat on the untouched vertices. There are at most $1/\epsilon$
steps, each costing at most $\epsilon^2 n^2$ pairs. Delete the
remaining edges and take $\epsilon\to0$.

No resulting clique occupies $n-o(n)$ vertices on a subsequence.
Otherwise $\|K\|_F^2\ge4-o(1)$. The decreasing ratio
$(x-\log(1+x))/x^2$ for $x>-1$ gives
$$
 2-f_A(u)\ \ge\ \|K\|_F-\log(1+\|K\|_F),
$$
contradicting $2-L<2-\log3$. Thus every clique has at least a
fixed positive proportion of the vertices outside it.
All but $o(n)$ vertices had $o(n)$ incident edits, so for
almost every pair in a common clique there are $\Omega(n)$
coordinates at which both original entries are $-1$.
The row distance just proved forces $\lambda_{ij}=1+o(1)$
on such large pairs. Boundedness of the entries and the
negligible edit count now give
$$
                 \|G-C(\mathcal P)\|_F=o(n)                     \tag{9}
$$
for the clique partition $\mathcal P$, still allowing any number
of cliques. The changes of Section 2 cost only $o(n)$ more.

## 5. Selecting the four balanced parts

Let $w_i=|P_i|/n$ be the clique proportions. The array
$C(\mathcal P)-(n-2)I$ is close to $A$ as in (9), so its
uniform log determinant also tends to $L$ by the same zero-trace
perturbation estimate as in Section 2. The determinant formula is
$$
 F(w)=\prod_i(1+3w_i)(1-R_0),\qquad
 R_0=\sum_i\frac{w_i}{1+3w_i}.
$$
Thus $F(w)\to F_*=\exp L=1029/256$. Every finite probability
list satisfies $F(w)\le F_*$ by (2) applied to the array with
diagonal two and all other entries $-1$. Its weighted matrix
is positive definite since $R_0<1$.

For two entries $u,v$ of fixed sum, allowing zero entries, the
coefficient of $uv$ is
$$
 3(1-3R_{\mathrm{rest}})\prod_{\mathrm{rest}} (1+3w_i),
 \qquad
 R_{\mathrm{rest}}=\sum_{\mathrm{rest}}\frac{w_i}{1+3w_i}.
 \tag{10}
$$
The rest of the expression is constant at fixed sum. We justify
that no mass can escape into arbitrarily small parts. First
$\prod(1+3w_i)\le e^3$, while
$$
 1-R_0=\sum_i\frac{3w_i^2}{1+3w_i}\le3\max_i w_i .
$$
Hence the largest part $w$ stays bounded below. Splitting it in
half in (10) cannot improve $F$ by more than $o(1)$, so
$R_0-w/(1+3w)\ge1/3-o(1)$. In particular $R_0\ge1/3+\xi$
for some fixed $\xi>0$.

Fix any $0<\epsilon<\xi/2$. If parts of size at most
$\epsilon/4$ had total mass at least $\epsilon$, take some of
them of total mass $v\in[\epsilon/2,\epsilon]$ by adding
successively. Merge them to one part. At each step in (10) the
untouched outside parts alone contribute at least $1/3+\xi/2$
to $R_{\mathrm{rest}}$. The sum of the products of the merging
pairs is $(v^2-\sum_{\mathrm{chosen}} w_i^2)/2\ge v^2/4$.
The resulting fixed positive improvement is impossible.
Thus the mass of these small parts is eventually less than
$\epsilon$.

Sort the parts decreasingly, padding with zeros. Pass to a
coordinatewise convergent subsequence. The tail bound shows
that convergence holds in $\ell^1$ to a probability list.
The expression $F$ is continuous for this convergence, by
the Lipschitz bounds for $\log(1+3w)$ and $w/(1+3w)$.
The limiting list attains $F_*$ and the same upper bound
holds on all countable probability lists by finite approximation.
It has only finitely many positive parts. Otherwise two small
positive parts with sum $<\xi/2$ could be merged strictly
profitably by (10).

Finally merge at ties in (10) until no such pair remains. All
remaining parts must be equal, since every pair now has
$R_{\mathrm{rest}}<1/3$. With $r\ge5$ equal parts we would
have $R_{\mathrm{rest}}=(r-2)/(r+3)>1/3$. The values at
$r=1,2,3,4$ are respectively $3,15/4,4,1029/256$, so four
parts remain. There was no last tie merge, since splitting
one of four equal parts leaves $R_{\mathrm{rest}}=3/7$.
The only possible limit is therefore four quarters.

Moving $o(n)$ vertices gives a balanced four-part partition,
at a cost of $o(n)$ in Frobenius norm. This proves the forward
implication of (1). Conversely, normalized balanced four-part
matrices have eigenvalues bounded below away from zero and
differ from $I$ by bounded Frobenius norm. Their normalized
determinant tends to the claimed limit by the block formula.
A perturbation of trace zero and normalized Frobenius norm
$o(1)$ leaves its logarithm unchanged up to $o(1)$, proving
the converse.

## 6. Approximate action of a ternary factor

Let $n\equiv2\bmod3$ and let $H$ have entries in $\mu_3$ with
$$
 \frac{|\det H|}{n^{n/2}}\longrightarrow \frac{\sqrt{1029}}{16e}.
$$
Apply the row and column phase normalization of
[the finite bound](ehlich.md), Section 5. The off-diagonal Gram entries
then belong to $-1+3\mathbb Z[\omega]$ on both sides. By (1) each
Gram differs in Frobenius norm by $o(n)$ from its own balanced
four-part matrix. Write $X,Y$ for the two $n$-by-four matrices
of normalized part indicators, for rows and columns respectively,
and put
$$
 U=H/\sqrt n,\qquad D=(3I_4-J_4)/4,\qquad T=I_4+D.
$$
The conclusions give
$$
 UU^*=I+XDX^*+o_F(1),\qquad U^*U=I+YDY^*+o_F(1),
$$
where $o_F(1)$ means Frobenius norm tending to zero.
The operator norm of $U$ is bounded. From $(UU^*)U=U(U^*U)$
we get $XDX^*U-UYDY^*=o_F(1)$. Multiplying on the right by
$Y$ and projecting off the range of $X$, then using invertibility
of $D$, shows that $UY=XQ+o_F(1)$ with $Q=X^*UY$.
The adjoint argument gives $U^*X=YQ^*+o_F(1)$. Hence
$$
 Q^*Q=T+o_F(1),\qquad QQ^*=T+o_F(1).
$$
By compactness in dimension four, $Q$ is within $o(1)$ of some
$Q_0$ satisfying $Q_0^*Q_0=Q_0Q_0^*=T$ exactly. Such a matrix
acts by a scalar of modulus $\sqrt3/2$ on the constant line
and by $\sqrt7/2$ times a unitary on its orthogonal complement.

In particular if the parts are $P_a$ and $S_b$, for every pair
of parts we have
$$
 \frac1n\sum_{i\in P_a}
 \left|\frac1{\sqrt n}\sum_{j\in S_b} H_{ij}-(Q_0)_{ab}\right|^2
 +
 \frac1n\sum_{j\in S_b}
 \left|\frac1{\sqrt n}\sum_{i\in P_a} H_{ij}-(Q_0)_{ab}\right|^2
 =o(1).
$$
This follows from the two approximations to $UY$ and $U^*X$
since all size ratios tend to one. The matrix $Q_0$ may vary
with $n$. The conclusion concerns mean square block sums and
does not assert exact divisibility of symbol counts.
