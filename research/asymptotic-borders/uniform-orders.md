# Uniform determinant bounds via rectangular grids

Write $D_3(n)$ for the maximum determinant modulus over matrices
with entries in $\mu_3=\{1,\omega,\omega^2\}$, and set
$d_3(n)=D_3(n)/n^{n/2}$. For a ternary matrix $W$ of order $n$
put
$$
 \mathcal E(W)=\frac{\|WW^*-nI\|_F^2}{n^2}=\frac{2Q(W)}{n^2}.
$$

**Theorem.** There is an absolute constant $c>0$ and a fixed
integer $L$ such that at **every** sufficiently large multiple
$n$ of $L$ there is a ternary matrix with
$$
            \mathcal E(W)\ll n^{-1/9+o(1)},\qquad
            d_3(n)\ge 1-O(n^{-1/9+o(1)}).
$$
At every positive integer $n$ we have $d_3(n)\ge c$.
One may take $L=3\cdot36^2=3888$.

Two independently chosen grid dimensions $t,s$ of size
$x^{2/9}$ allow us to use one nearby prime at scale $x^{5/9}$.
A failed search for this prime forces an entire interval of
exceptional centers, so a logarithmic exceptional-set saving
suffices. Only a sparse subset of cells in the grid need the
order from this prime. All other cells use the finer spacing
available at multiples of a common modulus by
[inflation](inflation.md).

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

## 2. Finding a grid with one nearby prime

Put $b=36$. Let $x$ be a sufficiently large real target and take
$K=108^e=x^{o(1)}$ as in the uniform inflation theorem, so all
positive multiples of $K$ up to $20x$ are ternary Hadamard orders.
We will obtain, for **any** integer $r$, an order $N$ and a
ternary matrix $W$ of that order with
$$
 \frac{N}{b^2}\in\mathbb Z,\qquad
 \frac{N}{b^2}\equiv r\pmod K,\qquad
 |N-x|\le x^{4/9+o(1)},\qquad
 \mathcal E(W)\le x^{-1/9+o(1)}.                         \tag{1}
$$

Set
$$
             Y=x^{2/9},\quad M=\frac{x}{b^3Y^2},\quad
             H=\lceil x^{1/9}\rceil.
$$
We call an integer $u$ available if $2u-1$ is a prime congruent
to one modulo twelve. Then $u$ is coprime to $K$, and $bu$ is
a ternary Hadamard order by the [conference construction](sign.md).

We claim there are available $u,v\in[Y,2Y]$ and an available
$g$ with
$$
            y+5H\le g\le y+15H,\qquad
            y=\left\lfloor\frac{x}{b^3uv}\right\rfloor .   \tag{2}
$$
We use only the fixed-modulus case of
[D. Koukoulopoulos, *Primes in short arithmetic progressions*,
Theorem 1.3](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=3).
For any fixed $A>0$, at most $O_A(M/\log^A M)$ integer
centers $a\in[1,4M]$ have no prime congruent to one modulo twelve
in $(a,a+H]$. Indeed take $Q=12$ and $\epsilon=1/15$ in that
theorem with upper endpoint $4M$. Its condition on $Q$ holds
since $H\asymp M^{1/5}$ and $1/5>1/15+1/15$.

Consider integers $d\in[Y^2,4Y^2]$ and set
$y_d=\lfloor x/(b^3d)\rfloor$. Call $d$ bad if there is no
available $g$ in $[y_d+5H,y_d+15H]$. Every such $d$ forces
all the integer centers in $[2y_d+12H,2y_d+14H]$ to be
exceptional. For large $x$ these centers lie in $[1,4M]$
since $M/4-1\le y_d\le M$. These intervals have bounded
overlap, since the unfloored values at consecutive integers
are spaced by at least
$$
                 \frac{x}{16b^3Y^4}\asymp H .
$$
Consequently there are $O_A(M/(H\log^A M))=
O_A(Y^2/\log^A Y)$ bad products.

There are $\gg Y/\log Y$ available numbers in $[Y,2Y]$ by
the fixed-progression prime number theorem. The number of
ordered pairs with bad product is at most
$$
   \left(\#\{d\text{ bad}\}\sum_{d\le4Y^2}\tau(d)^2\right)^{1/2}
       \ll_A Y^2(\log Y)^{(3-A)/2},
$$
where $\tau$ counts positive divisors. Indeed $\tau(d)^2$
is at most the number of ordered factorizations into four
positive integers, by $(a+1)^2\le\binom{a+3}{3}$ at each
prime power. Sum trivially over the fourth factor and use
three harmonic sums. Taking $A=10$ proves (2).

Set $t=bu$, $s=bv$. Choose the unique integer
$z\in[by,by+K)$ with $uvz\equiv r\bmod K$. Then
$N=b^2uvz$ gives the first three assertions of (1), since
$|z-bx/(b^3uv)|\le K+b$. We will fill a $t$ by $s$ grid with
mean cell order $z$ and small squared deviations.

## 3. Balancing the rectangular grid

We will twice use an elementary rounding fact. Nonnegative
integer margins $r_i,c_j$ with common positive total $S$ can
be realized by a nonnegative integer matrix with entries at
most $\lceil r_i c_j/S\rceil$. Start with the real matrix
$r_i c_j/S$. The bipartite graph of its fractional entries,
if nonempty, has all nonisolated vertices of degree at least
two because the margins are integral. On an even cycle
alternately increase and decrease entries by the same amount
until one of them first reaches an integer. This preserves
all sums, stays within the original floors and ceilings and
terminates.

Work in units of $b$. We need a $bu$ by $bv$ array of integers
with row sums $vz$ and column sums $uz$, each entry giving a
ternary Hadamard order after multiplication by $b$. Initially
put
$$
                  A=K(\lfloor y/K\rfloor-4)
$$
in every cell. This positive integer is divisible by $K$ and
$4K\le z/b-A<6K$. View the array as $u$ by $v$ blocks of
size $b$ by $b$.

For each block row choose an integer $r_i$ and for each block
column an integer $c_j$ satisfying
$$
 g r_i\equiv vz\bmod K,\qquad g c_j\equiv uz\bmod K,
 \qquad \sum_i r_i=\sum_j c_j,\qquad
                      K\le r_i,c_j\le 6K .
$$
Indeed, first take representatives in $[K,2K)$ using that
$g$ is coprime to $K$. Their totals agree modulo $K$.
Raise the smaller total to the larger by distributing the
required multiples of $K$ as evenly as possible on the smaller
side. The final average on that side is at most $4K$ since
$u/v\in[1/2,2]$, so the displayed bounds hold.

Use the rounding fact to select a zero-one array of blocks
with these margins. This is possible since the unrounded
entries are at most $36K^2/(YK)=o(1)$. In each selected
block replace the entries on its main diagonal by $g$.
All row and column sums are now correct modulo $K$.
There are $O(K)$ special cells in any row or column, each
increased by $O(H)$ since $K=o(H)$.

All rows in block row $i$ have the same remaining requirement
$KR_i$, and all columns in block column $j$ have the same
remaining requirement $KC_j$. Since $KH=o(KY)$ and
$4K\le z/b-A<6K$, these integers satisfy
$$
  3bv\le R_i\le6bv,\qquad 3bu\le C_j\le6bu,\qquad
                \sum_i R_i=\sum_j C_j .
$$
Use the rounding fact again to get a nonnegative integer
$u$ by $v$ array $a_{ij}$ with margins $R_i,C_j$ and
$a_{ij}\le12b$. In block $(i,j)$ add $Ka_{ij}$ to each
position whose column index minus row index is one modulo $b$.
This achieves the exact margins without touching the special
cells.

All nonspecial entries remain positive multiples of $K$, with
the resulting orders well below $20x$. These cells admit exact
ternary Hadamard matrices by inflation. The special cells have
order $bg$, also exact by (2).

Apply §1 with $m_0=bA$. There are $O(YK)$ special cells, each
within $O(H)$ of $m_0$, and $O(Y^2)$ other cells within $O(K)$.
All cell orders are asymptotic to $\bar m=z\asymp M$. Hence
$$
 \mathcal D=\frac{B}{\bar m}
 \ll \frac{YKH^2+Y^2K^2}{M}
 \le x^{-1/9+o(1)} .
$$
This proves (1).

## 4. Hitting the prescribed order and adding bounded borders

Let $n$ be a sufficiently large multiple of $L=3b^2$.
Use (1) with $x=n/9$ and $r=n/(3b^2)$. Then $N\equiv n/3\bmod K$.
Choose $M_1$ a nearest multiple of $K$ to $x$ and set
$M_2=n/3-N-M_1$. Both are positive multiples of $K$ below
$20x$, hence both admit exact ternary Hadamard matrices.

Use §1 once more for a three by three grid with the orders
$N,M_1,M_2$ on its three cyclic diagonals. Its total order
is exactly $n$. Use a copy of the matrix from (1) in each
cell of order $N$ on the first diagonal and exact matrices
on the other two diagonals. All orders differ from $x$ by
at most $x^{4/9+o(1)}$. Taking their minimum as $m_0$
gives
$$
       \mathcal E(W)\ll 3x^{-1/9+o(1)}
                    +x^{8/9+o(1)}/x = n^{-1/9+o(1)}.
$$
The eigenvalues $1+u_i$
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
