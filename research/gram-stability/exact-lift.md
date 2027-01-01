# Simultaneous distances between exact ternary Hadamard matrices

Let $\omega=e^{2\pi i/3}$. Write $\mathrm{BH}(n,3)$ for the
matrices $X$ of order $n$ with entries in $\mu_3=\{1,\omega,\omega^2\}$
and $XX^*=nI$. Let $d$ be entrywise Hamming distance, with row
and column labels fixed. We count changes even if the two matrices
are equivalent by permutations or phase scalings.

**Theorem.** The closure of the set of normalized positive distances
$d(X,Y)/n$ over all orders is exactly $[1,\infty)$. More precisely,
given finitely many real numbers $a_1,\ldots,a_l\ge1$ and
$\varepsilon>0$, there are $2^l$ matrices $X_S$ at a single order
$n$, indexed by subsets of $\{1,\ldots,l\}$, such that
$$
 \left|\frac{d(X_S,X_T)}{n}-
             \sum_{i\in S\mathbin{\triangle} T}a_i\right|<\varepsilon
 \qquad\text{for all }S,T.
$$
Here $\triangle$ denotes symmetric difference. Every one of the
$l$ changes can be made independently. Each changes strictly more
than $n$ entries.

The [inverse theorem](second-distance.md) gives the lower bound
one. At powers of three there is no distance ratio in $(1,4/3)$.
By contrast, arbitrary finite lists in this interval can be
approximated at one common order. We prove this by first solving
the compressed equation of the inverse theorem. A separate
[lifting lemma](lifting-lemma.md) realizes the desired block
averages without losing orthogonality. The auxiliary dimensions are
very large. This argument gives no practical bound on the smallest
order needed.

## 1. An exact family

For an integer $r\ge1$ put
$$
 p=9^r,\qquad q_0=(p+3)/4,\qquad \lambda=p^2+\tfrac34.
$$
For arbitrary integers $q_i\ge q_0$ the exact distances will be
$$
 \frac{d(X_S,X_T)}n=
 \sum_{i\in S\mathbin{\triangle} T}\frac{4p q_i}{\lambda}. \tag{1}
$$
Indeed the smallest summand available is
$$
 \frac{p(p+3)}{p^2+3/4}=1+\frac{3p-3/4}{p^2+3/4}>1
$$
and the step is $4p/\lambda$. The excess of the smallest summand
above one is less than one step. Taking
$q_i=\max(q_0,\lceil a_i\lambda/(4p)\rceil)$ and $4pl/\lambda<\varepsilon$
therefore proves the approximation assertion once (1) is established.

## 2. Build just the matrix of block averages

First take a single integer $q\ge q_0$. We construct a matrix $B$
of order $4pq$, with diagonal entries one and other entries in
$\{0\}\cup\mu_3\cup(\mu_3/2)\cup(-\mu_3/2)$, satisfying
$$
 BB^*=B'B'^*=\lambda I,\qquad B'=B+(\omega-1)I.
$$
Writing $B=I+\omega^2 C$ reduces this to finding a Hermitian
matrix $C$ with zero diagonal and $C^2-C=(\lambda-1)I$.
Equivalently, take $C=I/2+pL$ for a Hermitian involution $L$
with diagonal entries $-1/(2p)$.

Partition the points into $4q$ groups of size $p$, and the
groups into $q$ quartets. On the quartets take a simple regular
graph of degree $(p-1)/4$. Such a graph exists since the degree
is even and less than $q$. On a circle of $q$ vertices join each
to its nearest $(p-1)/8$ neighbours on either side.

Identify each group with $\mathbb F_3^{2r}$. Take its orthonormal
basis of additive characters divided by $\sqrt p$. Each group has
exactly $p-1$ groups in adjacent quartets. Assign its nontrivial
characters bijectively to those groups. Define $L$ on this basis
as follows.

* For groups in adjacent quartets exchange their two basis
  vectors assigned to one another.
* On the four constant directions of each quartet use
  $J_4/2-I_4$, where $J_4$ is the all-ones matrix.

These operations act on disjoint summands, and $(J_4/2-I_4)^2=I_4$.
In the point coordinates the entries of $2pL$ are

* $-1$ within a group, including the diagonal,
* $1$ between distinct groups of the same quartet,
* members of $2\mu_3$ between adjacent quartets,
* zero elsewhere.

Indeed each ordered group pair in adjacent quartets contributes
one outer product of normalized characters. This gives exactly
the required diagonal and alphabet. As $C=C^*$, both Grams
equal $I-C+C^2=\lambda I$.

## 3. Independently replace the diagonal squares

Take the direct sum $B$ of the $l$ matrices just constructed,
using $q=q_i$ on summand $i$. This is where the zero entries
in the alphabet matter. Replacing precisely the summands indexed
by $S$ by their primed versions gives a matrix $B_S$ still having
Gram $\lambda I$.

By the [lifting lemma](lifting-lemma.md) there are $h$ and
$X\in\mathrm{BH}(n,3)$, $n=\lambda h^2$, whose normalized
indicator matrices $P,Q$ for disjoint row and column sets of size
$h$ satisfy
$$
 XQ=hPB,\qquad X^*P=hQB^*.
$$
Every diagonal square is all ones, since each of its rows has
average one. In orthonormal bases starting with $P,Q$ the matrix
$X$ is a direct sum with first summand $hB$. Set
$$
 X_S=X+hP(B_S-B)Q^*.
$$
Each change replaces ones by $\omega$ on whole diagonal squares.
It preserves the Gram by the direct sum. Summand $i$ has $4pq_i$
squares, each of area $h^2$. This proves (1).

## 4. Exactness at this scale

Fix $p=9^r$, $r\ge1$, and $n/h^2=p^2+3/4$. Suppose two
ternary Hadamard matrices differ on exactly $m>0$ disjoint
squares of side $h$, disjoint in both rows and columns, each
changed from ones to $\omega$. Then $m=4pq$ with $q\ge q_0$.
This shows that (1) uses all the possible sizes of single
changes in this model, with no upper bound on $t/n$ assumed.

Indeed with $P,Q$ as before the difference is
$D=h(\omega-1)PQ^*$. Expanding $DD^*X=XD^*D$ as in the
[inverse theorem](second-distance.md) gives $PP^*X=XQQ^*$.
Thus $B=P^*XQ/h$ has diagonal one and, as in Section 2,
$C=\omega(B-I)$ is Hermitian with $C^2-C=(\lambda-1)I$.
The involution $L=(C-I/2)/p$ has trace $-m/(2p)$, so its positive
eigenspace has dimension $m(2p-1)/(4p)$. Coprimality gives
$4p\mid m$. Every entry of $B$ has modulus at most one, so
$\lambda\le m$. Since $p\equiv1\bmod4$, this gives
$q\ge(p+3)/4$.
