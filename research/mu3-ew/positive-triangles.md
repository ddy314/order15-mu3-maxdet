# Pure Gram factors with positive triangles at infinitely many orders

Let $p$ be a prime congruent to five modulo six, $a\ge1$,
$q=p^{2a}$, $v=q+1$ and $n=3v$. Write
$\omega=\exp(2\pi i/3)$ and $\delta=\omega-\omega^2$.
There is a matrix $H$ over $\mu_3$ with
$$
 HH^*=H^*H=nI_n+3I_v\otimes(J_3-I_3).
 \tag{1}
$$
Thus both supports are disjoint unions of positive triangles, with
no isolated vertices. The matrix is pure and has
$$
 Q(H)=9n,\qquad
 \frac{|\det H|^2}{n^n}
   =\left((1+6/n)(1-3/n)^2\right)^{n/3}.
$$
Consequently both bounds in the [minimum degree theorem](cliques.md)
are sharp for $d=2$. The determinant ratio is $1-9/(2n)+O(n^{-2})$.
The orders are $6\bmod18$. The optimization here is in the
class with one row colour and at least two nonorthogonal
partners per row. There is no claim of global optimality or
of nonexistence of ternary Hadamard matrices at these orders.

## Construction

Take the quadratic character $\sigma$ and a multiplicative character
$\chi$ of order three on $\mathbb F_q^\times$. Index the $v$
block rows and columns by $\mathbb F_q\cup\{\infty\}$.
On a pair $i\ne j$ use the two labels
$$
 (s,z)=(\sigma(i-j),\chi(i-j))
$$
when both points are finite, and $(s,z)=(1,1)$ if one is infinite.
For $z=\omega^u$ let $P_z$ be the cyclic permutation acting on the
vectors $(1,\omega^k,\omega^{2k})^T$ by the eigenvalues $z^k$ for
$k=0,1,2$. Equivalently, on a vector indexed by $\mathbb F_3$ it
replaces coordinate $x$ by the old coordinate $x+u$. Put
$$
 H_{ii}=J_3,\qquad H_{ij}=P_z+\omega^s(J_3-P_z)\quad(i\ne j).
$$
All entries are third roots.

## The three orthogonal modes

In the constant mode the matrix is $3I_v+\delta C$, where $C$
is the real symmetric conference matrix with zero diagonal and
off-diagonal entries $s$. Indeed $1+2\omega^s=s\delta$ and
$\sigma(-1)=1$ since $4\mid q-1$. We have $CC^*=qI_v$.
The finite rows before bordering have sum zero and norms squared
$q-1$. The inner product of two distinct finite rows is $-1$ by
the substitution $(i-x)/(j-x)$. The constant mode therefore has
both Gram matrices equal to $(9+3q)I_v$.

For either $k=1,2$ the diagonal vanishes, the entries against the
border are $1-\omega$, and the finite part is convolution with
$$
 f_k=\frac32\chi^k-\frac{\delta}2\,\sigma\chi^k,
$$
using zero extensions of the characters at the origin. This follows
from $1-\omega^s=(3-s\delta)/2$.

For clarity use the additive character
$\psi(x)=\exp(2\pi i\,\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}(x)/p)$.
If $\theta=\chi^k$ or $\sigma\chi^k$, then
$$
 G(\theta)=\sum_x\theta(x)\psi(x)
 \quad\text{is real and}\quad |G(\theta)|^2=q .
$$
Indeed Frobenius preserves $\psi$ and takes $\theta$ to
$\bar\theta$ since $p\equiv-1\bmod6$. As $\theta(-1)=1$, replacing
$x$ by $-x$ then gives reality. For the norm, putting $x=ty$
in the double sum gives
$$
 |G(\theta)|^2
 =\sum_t\theta(t)\sum_{y\ne0}\psi((t-1)y)
 =(q-1)-\sum_{t\ne1}\theta(t)=q.
$$
Here both characters are nontrivial.

At any nonzero additive frequency $b$ the transform of $f_k$
is therefore
$$
 \bar\chi^k(b)
 \left(\frac32G(\chi^k)-\frac{\delta}2\,\sigma(b)G(\sigma\chi^k)\right).
$$
The two terms in parentheses are perpendicular in the complex plane.
The squared modulus is $(9/4+3/4)q=3q$. The zero frequency vanishes.
Thus the finite Gram is $3qI_q-3J_q$ by Fourier diagonalization.
The border has squared entry modulus three, cancels the $-3J_q$
term and contributes an orthogonal row of norm squared $3q$.
Both Gram matrices on this mode are $3qI_v$.

Returning to the original coordinates, the constant projection in
each triple is $J_3/3$. The Gram is therefore
$3qI_n+9I_v\otimes(J_3/3)$, exactly (1). Each triangle contributes
three edges of squared modulus nine, proving the energy. The
determinant formula follows from the two eigenvalues.
