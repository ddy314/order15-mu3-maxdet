# Uniform determinant bounds via rectangular grids

Write $D_3(n)$ for the maximum determinant modulus over matrices
with entries in $\mu_3=\{1,\omega,\omega^2\}$, and set
$d_3(n)=D_3(n)/n^{n/2}$. For a ternary matrix $W$ of order $n$
put
$$
 \mathcal E(W)=\frac{\|WW^*-nI\|_F^2}{n^2}=\frac{2Q(W)}{n^2}.
$$

**Theorem.** There are absolute constants $\rho,c>0$ and a fixed
integer $L$ such that at **every** sufficiently large multiple
$n$ of $L$ there is a ternary matrix with
$$
            \mathcal E(W)\ll n^{-\rho},\qquad
            d_3(n)\ge 1-O(n^{-\rho}).
$$
At every positive integer $n$ we have $d_3(n)\ge c$.
One may take $L=3\cdot36^3=139968$.

The main point is to use two independently varying grid dimensions
$t,s$ just below $n^{1/4}$. Their products sample enough centers to
avoid the exceptional set in the [shifted products lemma](shifted-products.md).
Only $O(t+s)$ cells of a grid need the orders from that lemma.
All other cells use the finer spacing available at multiples
of a common modulus by [inflation](inflation.md).

## 1. A rectangular grid estimate

Let $t,s$ be ternary Hadamard orders. In each cell $(i,j)$ of a
$t$ by $s$ grid put a ternary square matrix $W_{ij}$ of order
$m_{ij}$. Suppose the array of orders has constant row sums and
constant column sums. Write
$$
 N=\sum_{ij}m_{ij},\quad \bar m=N/(ts),\quad
 d_{ij}=m_{ij}-m_0,\quad B=\sum_{ij}d_{ij}^2,
$$
where $m_0$ is any positive integer at most the smallest order.
Suppose $m_{ij}\le2\bar m$. If
$$
          \mathcal D=\sum_{ij}\mathcal E(W_{ij})+B/\bar m=o(1),
$$
there is a ternary matrix $W$ of order $N$ with
$\mathcal E(W)\ll\mathcal D$, with an absolute implied constant.

Start with the direct sum of the cells, scaled by $\sqrt{ts}$.
Call the first $m_0$ row or column labels in each cell ordinary,
and the rest extra. Partition the row labels into groups of size
$s$ and the column labels into groups of size $t$ as follows.

* At each fixed grid row and ordinary row label, group all its
  copies across the $s$ columns. At each fixed grid column and
  ordinary column label, group all its copies across the $t$ rows.
* For the extra row labels, take one from each grid column per
  group. This is possible because the column sums of $d_{ij}$
  are equal. For the extra column labels, take one from each
  grid row per group, using the equal row sums.

Apply normalized ternary Hadamard matrices to the groups on the
left and the adjoints of normalized ternary Hadamard matrices on
the right. Any group pair with at least one ordinary group has
exactly one contributing entry of the direct sum. Thus outside
the extra corner the resulting matrix $W_0$ is ternary.

By unitary invariance and the triangle inequality,
$$
 \frac{\|W_0W_0^*-NI\|_F^2}{N^2}
 \le \frac{2}{\bar m^2}
 \sum_{ij}\left(m_{ij}^2\mathcal E(W_{ij})
           + m_{ij}(m_{ij}-\bar m)^2\right)
 \ll \mathcal D ,
$$
using $\sum(m_{ij}-\bar m)^2\le B$. In particular
$\|W_0\|_{\rm op}=O(\sqrt N)$. The extra corner has Frobenius
norm $\sqrt{tsB}$, as seen before the changes of basis. Replacing
it by third roots adds a matrix of Frobenius norm at most
$\sqrt{tsB}+\sum d_{ij}\le2\sqrt{tsB}$. The Gram error added
is therefore $O(\sqrt{NtsB}+tsB)$ in Frobenius norm.
Since $tsB/N=B/\bar m$, this proves the estimate.

## 2. Choosing a center and prescribing a residue

Put $b=36$, $F=b^2=1296$. Fix $\gamma=1/10$ and take a positive
exceptional exponent $\delta<1$ in the shifted products lemma
for this $\gamma$. Choose
$$
           0<\eta<\min(1/100,\delta/20).
$$
Let $x$ be a sufficiently large real target and take
$K=108^e=x^{o(1)}$ as in the uniform inflation theorem, so all
positive multiples of $K$ up to $20x$ are ternary Hadamard orders.
We will obtain, for **any** integer $r$, an order $N$ and a
ternary matrix $W$ of that order satisfying
$$
 \frac{N}{bF}\in\mathbb Z,\qquad
 \frac{N}{bF}\equiv r\pmod K,\qquad
 |N-x|\le x^{1/2-2\eta+o(1)},\qquad
 \mathcal E(W)\le x^{-4\eta+o(1)}.                     \tag{1}
$$

Let $Y=x^{1/4-\eta}$ and $M=x/(F^2Y^2)$. Independently choose
$u,v\in[Y,2Y]$ of the form $(p+1)/2$ with $p$ prime and
$p\equiv1\bmod12$. There are $\gg Y/\log Y$ choices for each,
by the prime number theorem in this fixed progression.
Then $\gcd(uv,K)=1$ and
$$
                   t=bu,\quad s=bv
$$
are ternary Hadamard orders by the [conference construction](sign.md).

Set $H=\lceil M^\gamma\rceil$ and use the integer centers
$$
          y+10H,\qquad y=\left\lfloor\frac{x}{F^2uv}\right\rfloor.
$$
Here $y$ lies between $M/4-1$ and $M$. Different products $uv$
give different centers, since even successive integers up to
$4Y^2$ give a spacing at least $x/(16F^2Y^4)\to\infty$ before
taking floors. Each product occurs at most $x^{o(1)}$ times.
Indeed the divisor bound $\tau(m)\ll_\epsilon m^\epsilon$
follows from $a+1\le p^{\epsilon a}$ for sufficiently large
primes $p$ and the bounded ratios $(a+1)/p^{\epsilon a}$ for
the finitely many remaining primes.
Thus we sample at least $x^{1/2-2\eta-o(1)}$ centers.

The shifted products lemma, applied on a bounded number of
dyadic intervals with lower endpoints between $M/8$ and $M$,
has $O(M^{1-\delta})$ exceptional centers. Its modulus condition
holds since $\log K=o(\log M)$. As
$(1/2+2\eta)(1-\delta)<1/2-2\eta$, we may choose a good center.
Hence for every $w\bmod K$ with $w\equiv1\bmod3$ there is an
integer $z_w$ with
$$
        z_w\equiv w\bmod K,\qquad y+5H\le z_w\le y+15H,
        \qquad F z_w\text{ a ternary Hadamard order}.         \tag{2}
$$
The last fact follows by taking the tensor product of two
conference constructions for the two shifted primes.

Choose the unique integer $z\in[by,by+K)$ with $uvz\equiv r\bmod K$.
Our desired order is $N=bFuvz$, giving the first three assertions
of (1), since $|z-bx/(F^2uv)|\le K+b$. The remaining task is
to fill a $t$ by $s$ grid with mean cell order $Fz/b$ and small
squared deviations. The upward shift of the center in (2) will
keep every special cell above a common baseline without moving
that baseline far below $Fz/b$.

## 3. Balancing the rectangular grid

Work in units of $F$. We need a $bu$ by $bv$ array of integers
with row sums $vz$ and column sums $uz$, each entry giving a
ternary Hadamard order after multiplication by $F$. Initially
put
$$
                  A=K(\lfloor y/K\rfloor-4)
$$
in every cell. This positive integer is divisible by $K$ and
$4K\le z/b-A<6K$.

View the array as $u$ by $v$ blocks of size $b$ by $b$.
Partition $[0,uv)$ into $u$ intervals of length $v$ and also
into $v$ intervals of length $u$. Let $w_{ij}$ be the length
of the intersection of interval $i$ of the first partition
and interval $j$ of the second. This integer array has row sums
$v$, column sums $u$ and at most three nonzero entries in any
row or column, since $1/2\le u/v\le2$.

For each block with $w_{ij}>0$, choose $h_{ij}\in\{1,2,3\}$
congruent to $w_{ij}z$ modulo three. Express $w_{ij}z$ modulo
$K$ as a sum of $h_{ij}$ residues congruent to one modulo
three, by taking the first $h_{ij}-1$ residues equal to one.
For each of these residues $w$, replace all entries on a
separate cyclic diagonal of the block by $z_w$ from (2).
A cyclic diagonal consists of all positions with a fixed
column minus row index modulo $b$.

The row and column sums are now correct modulo $K$, since
each cyclic diagonal meets every row and column of its block
once. There are at most nine special cells in any row or
column, each increased by $O(H)$ in our units, as $K=o(H)$.
All rows in block row $i$ have the same remaining requirement
$KR_i$, and all columns in block column $j$ have the same
remaining requirement $KC_j$. Because $H=o(Y)$ and
$4K\le z/b-A<6K$, these integers satisfy
$$
  3bv\le R_i\le6bv,\qquad 3bu\le C_j\le6bu,\qquad
                \sum_i R_i=\sum_j C_j=S .
$$

There is a nonnegative integer $u$ by $v$ array $a_{ij}$ with
these margins and $a_{ij}\le12b$. Start from $R_i C_j/S\le12b$.
If fractional entries occur, form the bipartite graph of their
positions. All its nonisolated vertices have degree at least two
because the margins are integral. On an even cycle alternately
increase and decrease the entries by the same amount until one
of them first reaches an integer. This preserves all sums, stays
within the original floors and ceilings and terminates.

In each block add $K a_{ij}$ along one unused cyclic diagonal.
This achieves the exact margins. All nonspecial entries
remain positive multiples of $K$, with the resulting orders
well below $20x$. These cells have exact ternary Hadamard
matrices by inflation. The special cells have them by (2).

Apply §1 with $m_0=FA$. There are $O(Y)$ special cells, each
within $O(H)$ of $m_0$, and $O(Y^2)$ other cells within $O(K)$.
All cell orders are asymptotic to $\bar m=Fz/b\asymp M$.
Hence
$$
 \mathcal D=\frac{B}{\bar m}
 \ll \frac{YH^2+Y^2K^2}{M}
 \le x^{-4\eta+o(1)} .
$$
Here $YH^2/M\ll x^{-3/20-13\eta/5}$ and
$Y^2K^2/M=x^{-4\eta+o(1)}$.
This proves (1).

## 4. Hitting the prescribed order and adding bounded borders

Let $n$ be a sufficiently large multiple of $L=3bF$.
Use (1) with $x=n/9$ and $r=n/(3bF)$. Then $N\equiv n/3\bmod K$.
Choose $M_1$ a nearest multiple of $K$ to $x$ and set
$M_2=n/3-N-M_1$. Both are positive multiples of $K$ below
$20x$, hence both admit exact ternary Hadamard matrices.

Use §1 once more for a three by three grid with the orders
$N,M_1,M_2$ on its three cyclic diagonals. Its total order
is exactly $n$. Use a copy of the matrix from (1) in each
cell of order $N$ on the first diagonal and exact matrices
on the other two diagonals. All orders differ from $x$ by
at most $x^{1/2-2\eta+o(1)}$. Taking their minimum as $m_0$
gives
$$
       \mathcal E(W)\ll 3x^{-4\eta+o(1)}
                    +x^{1-4\eta+o(1)}/x = n^{-4\eta+o(1)}.
$$
In particular $\rho=3\eta$ suffices. The eigenvalues $1+u_i$
of $WW^*/n$ have $\sum u_i=0$ and $\sum u_i^2=\mathcal E(W)$.
Expanding $\log(1+u_i)$ proves the asserted ratio bound.

Finally, the [correlated border estimate](almost-all-orders.md)
gives for each fixed $0\le a<L$
$$
 \liminf_{k\to\infty}d_3(kL+a)
       \ \ge\ \left(\frac{3\sqrt3}{4\sqrt{\pi e}}\right)^a .
$$
For a direct positive lower bound it also suffices to border one
row and column at a time. Given any nonsingular ternary matrix
$V$ of order $k$, choose a column $b$ of independent uniform
third roots and write $v=V^{-1}b$. For each row $u$ of $V^{-1}$,
$$
 \mathbb E|ub|^2=\|u\|_2^2,\qquad
 \mathbb E|ub|^4\le2\|u\|_2^4,
$$
by expansion, so Hölder gives $\mathbb E|ub|\ge\|u\|_2/\sqrt 2$.
Also $\|u\|_2\ge1/\sqrt k$ by pairing with the corresponding
column of $V$. Choose $b$ with $\|v\|_1\ge\sqrt{k/2}$, then a
ternary row $c$ with $\operatorname{Re}(cv)\ge\|v\|_1/2$.
One of the three corner values $\xi$ satisfies
$|\xi-cv|\ge|cv|$ by averaging squared moduli. The Schur
complement thus gives
$$
 d_3(k+1)\ge d_3(k)\frac{\sqrt k}{2\sqrt{2(k+1)}}
                  (1+1/k)^{-k/2}\ge d_3(k)/(4\sqrt e).
$$
This also proves positivity at every small order by induction
from order one. As at most $L-1$ borders are needed at large
orders, an absolute positive lower bound follows.
