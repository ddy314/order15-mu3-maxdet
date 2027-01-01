# Constructing a factor of the pair and triangle Gram

Let $t$ be positive and odd, $k=3(t+1)$, $n=9t+6=2k+3t$.
Use the perturbation $T$ consisting of $k$ exchange matrices of
order two and $t$ copies of $I_3-J_3$. We ask for a matrix $H$
over $\mu_3$ with

$$
 HH^*=H^*H=nI+3T. \tag{1}
$$

This is the equality case suggested by the
[bound from triples](triangles.md). Only the factorization problem
is considered here, without any lower bound on the order.

**Criterion.** Such a matrix exists if and only if the following
independent tasks are feasible.

1. Find a ternary Hadamard matrix $D$ of order $t$.
2. Choose two $k$-square arrays $S,W$ with each pair of corresponding
   entries of one of the forms
   $$
   (2\beta,0),\qquad (-\beta,\beta),\qquad(-\beta,-\beta),
   \qquad \beta\in\mu_3.
   $$
   Require $WW^*=(k-2)I$. Choose two $k\times 2t$ arrays $B,C$
   with entries zero or third roots. In every row of either array
   exactly one entry in each successive pair of columns is nonzero.
   Require
   $$
   A=\begin{pmatrix} S&\sqrt6\,B\\ \sqrt6\, C^*&0\end{pmatrix},
   \qquad AA^*=3kI_{k+2t}.
   $$

There is no compatibility requirement between the two tasks.
Every factor in (1) is obtained from these data.

## Recovering the matrix

Use the unit vectors proportional to $(1,1),(1,-1)$ on a pair
and to $\mathbf1,w,\bar w$ on a triple, where $w=(1,\omega,\omega^2)^T$.
The eigenvalues of $T$ are $-2$ on the triple constants, $-1$
on pair differences and $+1$ on pair sums and the other two triple
directions. In these three spaces respectively, prescribe $H$ by

$$
 3D,\qquad (\omega-\omega^2)W,\qquad A . \tag{2}
$$

The products with their adjoints have scalar factors
$9t=n-6$, $3(k-2)=n-3$ and $3k=n+3$, as required by (1).
In the original coordinates a triple-to-triple block is constant,
equal to the appropriate entry of $D$. A pair-to-triple block has
two identical rows, each a third root times $w^T$ or $\bar w^T$,
according to the occupied coordinate of $B$. The factor $\sqrt6$
cancels the two normalizations. The reverse blocks follow from $C$.
Between pairs, the cell is

$$
 \frac12\begin{pmatrix}
 s+(\omega-\omega^2)z&s-(\omega-\omega^2)z\\
 s-(\omega-\omega^2)z&s+(\omega-\omega^2)z
 \end{pmatrix}
$$

for the corresponding entries $s,z$ of $S,W$. The three allowed
forms give two equal roots or the two other roots in either order.
Thus all entries really are third roots.

## Why these data are necessary

Equation (1) gives $TH=HT$, hence the three spaces in (2) are
preserved. Each entry on triple constants is a sum of three roots,
as in the proof of the bound from triples. Each row there has squared
norm $9t$, forcing maximum modulus three for all $t$ entries.
Thus the triple blocks are constant, the action there is $3D$ and
the lower right block of $A$ is zero.

A block from triples to a pair has identical rows because no triple
direction has eigenvalue $-1$. The common row sums to zero since
triple constants are preserved. Its three entries must therefore
be the three distinct roots. This gives the claimed format of $B$,
and adjunction gives that of $C$. A block between pairs must commute
with the exchange matrix. Its entries are $x,y$ in the first row
and $y,x$ in the second. Its sum and scaled difference are
$s=x+y$ and $z=(x-y)/(\omega-\omega^2)$, precisely the allowed
choices. This proves necessity.

## A restriction on the possible orders

For $t>3$, (1) requires $3\mid t$ and $t\equiv1\pmod4$.
In particular it can only hold at $n\equiv87\pmod{108}$ in this range.
The first condition follows from the orthogonality of two rows of $D$.
For the second note that

$$
 B^*B=\tfrac{k}{2}I_{2t},\qquad
 SS^*=3kI-6BB^*,\qquad
 \operatorname{rank}S=k-2t=t+3.
$$

But $S$ and $W$ have the same reduction modulo two, over the field
of four elements. Thus the rank of the reduction of $W$ is at most
$t+3$. If $t\equiv3\pmod4$ then $4\mid k$ and $k-2$ is divisible
by two exactly once. The equation $|\det W|^2=(k-2)^k$ shows that
$\det W$ has valuation $k/2$ at the inert prime two. A matrix of
rank $b$ modulo two has determinant divisible by $2^{k-b}$.
Indeed subtract combinations of $b$ basis columns from the rest
to make $k-b$ columns zero modulo two. Consequently
$k/2\le b\le t+3$, which gives $t\le3$.

The criterion leaves open existence at the remaining orders.
