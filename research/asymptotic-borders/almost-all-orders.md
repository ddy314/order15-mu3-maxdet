# A near-linear energy bound on almost every multiple of 3888

Let $D_3(n)$ be the largest determinant modulus of a square
matrix of order $n$ over $\mu_3=\{1,\omega,\omega^2\}$ with
$\omega=e^{2\pi i/3}$. Write
$$
           d_3(n)=D_3(n)n^{-n/2},\quad
           a=\frac{3\sqrt3}{4\sqrt{\pi e}},\quad L=3888 .
$$

**Theorem.** There are absolute constants $c_0,\delta>0$
such that
$$
           \#\{n\le x:d_3(n)<c_0\}=O(x^{1-\delta}).
$$
More precisely, for every fixed $0<\epsilon<1/3$ there is
$\delta_\epsilon>0$ such that, with
$O_\epsilon(x^{1-\delta_\epsilon})$ exceptions among the
multiples of $L$ up to $x$,
$$
             1-d_3(N)=O_\epsilon(N^{-1+\epsilon}).             \tag{1}
$$
For each fixed $r\ge0$, on the same good multiples,
$$
 \liminf_{\substack{N\to\infty\\N\ \mathrm{good}}}d_3(N+r)
                      \ge a^r.                                 \tag{2}
$$
Fixing one $\epsilon$ and using $0\le r<L$ gives the first
assertion with $c_0=a^{L-1}/2$. This constant is small. For
$r=1,2$ the lower bounds are $a$ and $a^2$ on sets of positive
density in the corresponding residue classes. The [rectangular construction](uniform-orders.md) gives a
positive lower bound at **every** order. To remove the
exceptional set it gives the weaker deficit $O(N^{-1/9+o(1)})$
on the same progression.

**Idea.** The [enlargement theorem](inflation.md) supplies a
complete progression of exact ternary Hadamard orders with a
spacing $K=X^{o(1)}$ near $X$. The unbounded spacing makes
paying a fixed cost per missing dimension expensive. Instead
we put three exact orders on a grid, with the **sum** prescribed.
One can use one or two orders from the
[conference construction](sign.md) to meet the congruence
condition for the remaining order. We obtain these orders
from [products of two shifted primes](shifted-products.md).
The grid allows an error of $X^{\epsilon/2}$ in the individual
orders while retaining the prescribed sum exactly.

## 1. A direct sum with arbitrary summands

Fix $t$ a power of three. Write $t=3^u$ and $G=\mathbb F_3^u$.
For each $a\in G$ let $m_a$ be a ternary Hadamard order. Write
$$
 m=\min_a m_a,\qquad d_a=m_a-m,\qquad h=\max_a d_a,\qquad
                    N=t\sum_a m_a.
$$
For $h=o(\sqrt m)$ we claim there is a ternary matrix $W$ with
$$
 \|WW^*-NI\|_F=O_t(h\sqrt N),\qquad
 |\det W|/N^{N/2}=1-O_t(h^2/N).                              \tag{3}
$$

Start with one Hadamard summand of size $m_{j-i}$ at every
cell $(i,j)$ of $G^2$. This gives a direct sum of order $N$.
Within each summand call the first $m$ labels ordinary and the
remaining $d_{j-i}$ extra. Reorder the row and column coordinates
into groups of $t$ as follows.

* For every $i$ and ordinary row label, group the copies at
  $(i,j)$ over all $j$. For each $j$ and ordinary column label,
  group the copies at $(i,j)$ over all $i$.
* For every $a$ and extra row or column label at that displacement,
  group the copies at $(i,i+a)$ over all $i$.

Multiply the direct sum by $t$ and apply on the two sides,
within every group, the normalized character matrix of $G$
and its adjoint. Each group pair meeting at least one ordinary
group has exactly one contributing summand, because a prescribed
row or column of $G^2$ meets a prescribed displacement once.
Consequently every resulting entry outside the extra corner
is a third root. The transformed matrix $W_0$ has squared
singular values $t^2m_a$, all within $O_t(h)$ of $N$.

The extra corner has side $t\sum_a d_a=O_t(h)$.
Before the unitary changes of basis its entries were bounded
by $t$, and the changes preserve the Frobenius norm of this
corner. Replacing it by arbitrary third roots costs $O_t(h)$
in Frobenius norm. The Gram bound in (3) follows from
$\|W_0\|_{\rm op}=O_t(\sqrt N)$ and the triangle inequality.
For the determinant, write $1+x_i$ for the eigenvalues of
$WW^*/N$. The Gram estimate gives $\sum x_i^2=O_t(h^2/N)=o(1)$.
Also $\sum x_i=0$ by the alphabet condition. Expanding
$\sum_i\log(1+x_i)$ proves (3).

## 2. Filling the grid at a specified total order

Use $t=3$ in §1. Take $N=3888v$ in a dyadic range $[X,2X]$
and put $m_*=N/9$. We seek three ternary Hadamard orders
$m_1,m_2,m_3$ with
$$
      m_1+m_2+m_3=1296v,\qquad |m_i-m_*|\ll X^\gamma ,
                       \qquad \gamma=\epsilon/2 .
$$
Choose $K=108^e$, $e=O(\log X/\log\log X)$, large enough
that every multiple of $K$ in $[X/20,X]$ is such an order.
The [enlargement theorem](inflation.md) gives this by choosing
one exponent that suffices for all cofactors up to $X$.
In particular $K=o(X^\gamma)$.

For $u\in\{1,3,6\}$ and $w\equiv1\bmod3$ we can use orders
of the form
$$
                  1296u z,\qquad
   z=\frac{p+1}{2}\frac{q+1}{2}\equiv w\bmod K ,
$$
where $p,q$ are primes congruent to one modulo three. Indeed
$1296z=18(p+1)\cdot18(q+1)$ is a product of two
[ternary Hadamard orders](sign.md), and $u$ is also such
an order. Tensor products multiply the orders.

By the [short interval lemma](shifted-products.md), for all but
$O_\epsilon(X^{1-\delta_\epsilon})$ of our $N$ the choices can be
made within $O(X^\gamma)$ of $m_*$ for all three $u$ and all
required $w$ at once. Apply the lemma to integer centers
$\lfloor m_* /(1296u)\rfloor$ at scales comparable to $X$.
A bounded number of dyadic ranges cover these centers, and each
integer center arises from a bounded number of $N$.

For each such good $N$ choose one or two pairs $(u,w)$ from
the following table. Each pair prescribes one order. When
$3\mid v$ put $b=v/3$.
$$
\begin{array}{c|cc}
 \text{condition}&(u_1,w_1)&(u_2,w_2)\\ \hline
 v\equiv1\bmod3 &(1,v)&\\
 v\equiv2\bmod3 &(1,v-1)&(1,1)\\
 v\equiv3\bmod9 &(3,b)&\\
 v\equiv6\bmod9 &(3,b-1)&(3,1)\\
 v\equiv0\bmod9 &(3,b-2)&(6,1)
\end{array}
$$
In every row all the $w_i$ are one modulo three and
$\sum u_iw_i=v$. Thus the remaining total is divisible by
$K$. If two positions are still free, use a multiple of $K$
nearest to $m_*$ for one. For the last position take the
exact remainder. It is a multiple of $K$ within $O(X^\gamma)$
of $m_*$ and hence in the range of the enlargement theorem.
This proves the asserted choice of orders.

Equation (3) now gives $1-d_3(N)=O_\epsilon(N^{2\gamma-1})$
and also a matrix with $Q=\|WW^*-NI\|_F^2/2=O_\epsilon(N^{1+\epsilon})$.
Summing over dyadic ranges gives (1), decreasing $\delta_\epsilon$
if necessary.

## 3. Moving a bounded number of places

For every nonsingular ternary matrix $W$ of order $N$ and
$0\le r\le N$,
$$
 D_3(N+r)\ge|\det W|\,(N)_r\,\alpha_N^r,\quad
 \alpha_N=\frac1N\mathbb E\max_{\xi\in\mu_3}
         \operatorname{Re}\big(\xi\sum_{i=1}^N b_i\big),      \tag{4}
$$
where $b_i$ are independent uniform third roots and $(N)_r$
is the falling factorial. The
[correlated border argument](all-orders.md) applies unchanged.
In fact if $c_j$ maximizes $\operatorname{Re}(c_j(W^*b)_j)$,
breaking ties uniformly, exchangeability and conjugation give
$\mathbb E[bc]=\alpha_N W$ for the row $c$. Take $r$ independent
pairs as the columns of $B$ and rows of $C$. In the permutation
expansion of $\det(CW^{-1}B)$ each cycle of length $j$ contributes
$\operatorname{tr}((W^{-1}\mathbb E[bc])^j)=N\alpha_N^j$.
The signed sum of $N$ to the number of cycles is $(N)_r$ by
inserting one index at a time. Filling the remaining corner by
independent uniform third roots preserves the expected determinant
with the corner zero, proving (4) by the Schur complement.

The planar central limit theorem gives
$\sqrt N\,\alpha_N\to3\sqrt3/(4\sqrt\pi)$.
Indeed the normalized sum tends to the rotationally invariant
complex Gaussian of mean squared modulus one. Its mean radius
is $\sqrt\pi/2$, and the mean angular factor is
$\frac{3}{2\pi}\int_{-\pi/3}^{\pi/3}\cos u\,du$.
The normalized maxima have bounded second moments, justifying
convergence of expectations. Divide (4) by $(N+r)^{(N+r)/2}$,
use (1) and let $N\to\infty$ to get (2).
