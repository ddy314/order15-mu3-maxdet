# Recovering rectangles with a linear error bound

Let $X,Y$ be order-$n$ ternary matrices, $t=d(X,Y)$ their Hamming
distance and $E=\max(Q(X),Q(Y))$, with
$Q(X)=\|XX^*-nI\|_F^2/2$. A rectangular pattern for the difference
$Y-X$ means a matrix of the form
$$
 D_0=(\rho-1)\sum_s x_s y_s^{\mathsf T},
 \qquad \rho\in\mu_3\setminus\{1\},
$$
where $x_s,y_s$ are third roots on their supports and zero elsewhere.
The row supports are disjoint, and so are the column supports.
The empty pattern is allowed.

**Theorem.** For $t<4n/3$ there is such a pattern with
$$
 \#\{(i,j):(Y-X)_{ij}\ne(D_0)_{ij}\}
 \le \frac{64E(n+\sqrt{2E})}{(4n/3-t)^2}. \tag{1}
$$
In particular, for any fixed $\epsilon>0$, at
$t\le(4/3-\epsilon)n$ and $E=o(n^2)$ the error is
$O_\epsilon(E/n)$. At $E=O(n)$ it is bounded independently of $n$.
The dependence on $E/n$ is sharp even just for recovering the support.
No assertion is made that correcting the pattern produces Hadamard
matrices.

There is no restriction on the number of rectangles in this theorem.
The [exact theorem](second-distance.md) also determines their areas and
the [near-equality theorem](trades.md) describes their cross phases when
the rank stays small. The point here is that an error bound for partial
row comparisons can be converted into a bound for an entire pattern
without losing a square root.

## 1. A small set of unreliable positions

Put $D=Y-X$, let $A$ be its support, and write $s=4n/3-t>0$.
Use the identity of the [distance theorem](separation.md)
$$
 F=nD+YD^*X=(YY^*-nI)X-Y(X^*X-nI).
$$
We have $\|F\|_F^2\le8E(n+\sqrt{2E})$, by the operator norm bounds
on $X,Y$. Mark as unreliable every position, changed or unchanged,
where $|F_{ij}|>\sqrt3\,s/2$. Their count $b$ satisfies
$$
 b\le\frac{32E(n+\sqrt{2E})}{3s^2}.
$$
It suffices to make at most $6b$ errors. When $b\ge2n/9$ the empty
pattern already does this. Hence assume $b<2n/9$.

All reliable changes have the same multiplier $\rho$. Indeed at
any reliable change $e=(i,j)$ the sum over $f=(k,l)\in A$ of
$$
 -Y_{il}\overline{D_{kl}}X_{kj}/D_{ij}
$$
lies within $s/2$ of $n$. These summands are third roots for the
same multiplier and negatives of third roots for the other multiplier.
The total loss in real part from one per term is at most
$t-n+s/2=t/4-s/4$. Thus strictly fewer than half of all changes can
have the other multiplier. If no reliable change exists, take the
empty pattern.

## 2. Rows agree wherever both comparisons are reliable

Suppose rows $i,i'$ have reliable changes in a common column $j$.
Apart from at most
$$
 \tfrac43(t-n+s/2)+b \tag{2}
$$
choices of $f=(k,l)\in A$, we have
$Y_{il}/X_{ij}=Y_{i'l}/X_{i'j}$. Indeed at most $b$ changes have
the other multiplier. For the remaining choices, each failure
of either summand in Section 1 to be one costs $3/2$.

For any column $a$ reliable in both rows, consider
$$
 z=\frac{D_{ia}}{(\rho-1)X_{ij}}
 -\frac{D_{i'a}}{(\rho-1)X_{i'j}} .
$$
This is a difference of elements of $\{0\}\cup\mu_3$. If it is
nonzero we can rotate by a sixth root to make its real part at least
one. After the same rotation the identity defining $F$ gives
$$
 n\le s+\tfrac32\big(\tfrac43(t-n+s/2)+b\big)
 =2n/3+3b/2<n ,
$$
a contradiction. Here the two errors from $F$ cost at most $s$ in all.
Only the exceptions of (2) contribute to the difference of the terms
from $YD^*X$, and each contributes at most $3/2$ in real part.
Indeed $\overline{D_{kl}}/(\rho-1)$ is a sixth root on $A$, so we
are taking a difference within one signed set of third roots.
Consequently $z=0$.

## 3. Completing the pattern

We have a partial array with reliable entries in $\{0\}\cup\mu_3$,
given by $D/(\rho-1)$ there, and $b$ holes. Any rows sharing a
known nonzero position are proportional wherever both entries are
known. Here is a general completion argument for such arrays.

Use any known nonzero entry $(i,j)$ as a potential pivot.
Let $I$ be the rows with a known nonzero in column $j$ and $J$ the
columns with a known nonzero in row $i$. By the row comparison, the
known part of $I\times J$ agrees with the rank-one array given by
column $j$ times row $i$ divided by the pivot. Fill this rectangle
and delete these rows and columns from the remaining problem.
This would sacrifice each known nonzero in $I\times J^c$ or
$I^c\times J$, called a cut. Count also all holes deleted with
the rows or columns, including those in the rectangle.

**Some pivot makes at most twice as many cuts as it deletes holes.**
Sum the cut counts over all pivots. A cut $(k,l)\in I\times J^c$
at pivot $(i,j)$ requires a hole at $(i,l)$ by the row comparison.
Charge it to that hole at the alternate pivot $(k,j)$, a known nonzero.
The alternate pivot deletes both the row and the column of the hole.
This charge is injective since the hole and alternate pivot recover
the original pivot and cut. For a cut $(k,l)\in I^c\times J$, the
row comparison in column $l$ requires a hole at $(k,j)$, and the
alternate pivot is $(i,l)$. This is a second injective charge.
The claimed averaging bound follows.

Choose such a pivot at each step. The row comparison passes to the
remaining subarray. When no pivot remains, set the rest to zero.
We lose at most $2b$ known nonzeros and make at most $b$ errors
at holes. This proves (1).

## 4. The error scale is necessary

Take a ternary Hadamard matrix $X$, multiply its first row by
$\rho$, then multiply $k$ positions of its second row by the same
$\rho$, where $1\le k\le n/6$. Call the result $Y$. After the
first change the matrix is still Hadamard. The perturbation of the
second row has squared norm $3k$. Its inner product with the previous
second row has squared modulus $3k^2$. Summing squared inner products
over the other rows by Parseval gives exactly
$$
 Q(Y)=3kn-3k^2=3k(n-k).
$$
In a rectangular pattern the two rows have either identical or
disjoint supports. In the first case at least $n-k$ positions must
be wrong, in the second at least $k$. Thus even support recovery
can require order $E/n$ errors at $t\le7n/6$.
