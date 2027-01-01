# Unitary matrices close to third roots at every order

A large determinant controls a sum over the singular values.
To control **every** singular value we give another use of the
[approximation by two primes](all-orders.md). Write
$\mu_3=\{1,\omega,\omega^2\}$, $\omega=\exp(2\pi i/3)$.

**Theorem.** For each fixed $0<\alpha<7/29$ and every sufficiently
large integer $n$ there exist

* a unitary $U$ of order $n$ with
  $\max_{i,j}\operatorname{dist}(\sqrt n\,U_{ij},\mu_3)\le n^{-\alpha}$,
* a matrix $H$ over $\mu_3$ of order $n$ with
  $\|H/\sqrt n-U\|_{\rm op}\le n^{-\alpha/2}$.

In particular all the singular values of $H/\sqrt n$ lie in
$[1-n^{-\alpha/2},1+n^{-\alpha/2}]$, so the least attainable
condition number tends to one. The determinant estimate for every
order in the companion note is stronger than the one implied by
this singular-value bound. The [graph construction](edges.md)
improves the singular-value estimate and controls the determinant
simultaneously. Its intermediate unitary permits entries near
zero. None of these estimates gives convergence of the unpowered
determinant ratio to one for all orders.

For the real sign analogue see
[Alexeev, Jasper and Mixon, Theorems 1 and 2](https://arxiv.org/pdf/2511.14653#page=2).
We use the same idea of rounding an exactly unitary matrix. For
the ternary alphabet we obtain that unitary by two operations.
A skew-Hermitian perturbation fills the diagonal of a character
matrix while retaining unitarity. A unitary map from the deleted
outputs back to the deleted inputs then changes the order.

## 1. Repairing a cubic character matrix

For a prime $p\equiv1\bmod3$ take a cubic character $\chi$ of order
three, extended by zero. Put $C_{xy}=\chi(x-y)$ on $\mathbb F_p$.
Then
$$
 C\mathbf1=C^*\mathbf1=0,\quad C^*C=CC^*=pI-J,\quad
 C^2=\tau\bar C,\qquad \tau=\sum_z\chi(z)\chi(1-z).
$$
The first two identities follow by character orthogonality and the
ratio calculation in the [conference construction](all-orders.md).
For the square, scale the summation variable by the difference
of the endpoints after translation. The diagonal vanishes since
$\sum\chi^2=0$ and $\chi(-1)=1$. Taking the norm of $C^2$ gives
$|\tau|=\sqrt p$ by normality.

Set $S=(C^*-C)/p$. This is skew-Hermitian, kills constants and has
norm at most $2/\sqrt p$. Therefore
$$
 U_p=e^S C/\sqrt p+J/p
$$
is unitary, with the two terms acting on complementary subspaces.
Moreover
$$
 SC=I-J/p-\tau\bar C/p,\qquad
 \|(e^S-I-S)C\|_{\rm op}=O(p^{-1/2}).
$$
Thus **every** entry of $\sqrt p\,U_p$ differs from the corresponding
entry of the ternary matrix $C+I$ by $O(p^{-1/2})$.

Choose a fixed $15/29<\theta<3/5$ with $(1-\theta)/2>\alpha$.
By Section 1 of the [order approximation](all-orders.md) with
$a=b=0$, choose primes $p,q\equiv1\bmod3$ such that
$$
 N=pq\ge n,\quad k=N-n=O(n^\theta),\qquad
 p\asymp n^\theta,\quad q\asymp n^{1-\theta}.
$$
Then $Z=U_p\otimes U_q$ is unitary and
$$
 \max_{i,j}\operatorname{dist}(\sqrt N\,Z_{ij},\mu_3)
       =O(n^{-(1-\theta)/2}). \tag{1}
$$

## 2. Changing the order without losing unitarity

If $k=0$ take $U=Z$. Otherwise choose $k$ rows and $k$ columns
and put them last, writing
$$
 Z=\begin{pmatrix}A&B\\ C&D\end{pmatrix}.
$$
Here $C$ denotes a new block and $D$ has order $k$. The choices
can be made with $\|D\|_{\rm op}\le1/2$. Indeed choose any $k$
rows, with restricted columns $z_i\in\mathbb C^k$, and choose a
uniform $k$-subset of the columns. We have
$\sum_i z_i z_i^*=I_k$ and $\max_i\|z_i\|^2=O(k/N)$ by (1).
Consequently
$$
 \mathbb E\operatorname{tr}((DD^*)^2)
 \le \frac kN\sum_i\|z_i\|^4
      +\frac{k^2}{N^2}\sum_{i,j}|z_i^*z_j|^2
 =O(k^3/N^2)=o(1).
$$
This bounds the expectation of the fourth power of the operator
norm.

Let $W$ be any diagonal unitary of order $k$. Define
$$
 U=A+BW(I-DW)^{-1}C. \tag{2}
$$
For input $x$ let $y=(I-DW)^{-1}Cx$. Then $Z$ takes $(x,Wy)$ to
$(Ux,y)$. Preservation of squared norms gives $\|Ux\|=\|x\|$.
Thus (2) is unitary of the desired size.

## 3. Choosing the phases

Fix a small $\gamma>0$ with
$$
 \gamma+(\theta-1)/2<-\alpha,\qquad
 2\gamma+2\theta-3/2<-\alpha .
$$
These inequalities are compatible since $\theta<3/5$.
Choose the diagonal entries $w_l$ of $W$ independently and
uniformly on the unit circle. For a homogeneous polynomial of
degree $a=1$ or $2$ in these variables,
$$
 P=\sum_{l_1,\ldots,l_a} c_{l_1,\ldots,l_a} w_{l_1}\cdots w_{l_a},
 \qquad
 \mathbb E|P|^{2r}\le(ar)!\left(\sum |c_{l_1,\ldots,l_a}|^2\right)^r .
$$
In the expansion of $P^r$ collect monomials with the same multiset
of indices. There are at most $(ar)!$ ordered terms per multiset,
so Cauchy–Schwarz gives the bound by orthogonality of distinct
monomials. It follows that in any fixed list of $O(N^2)$ such
polynomials we can simultaneously bound each modulus by $N^\gamma$
times its coefficient Euclidean norm. Use Markov's inequality with
a fixed integer $r>2/\gamma$ and the union bound.

For each row $b$ of $B$ and column $c$ of $C$, this gives
$$
 \begin{aligned}
 |bWc|&=O(N^\gamma\sqrt k/N),\\
 |bWDWc|&=O(N^\gamma k/N^{3/2}),\\
 \|bWD\|_2,\ \|DWc\|_2&=O(N^\gamma k/N).
 \end{aligned}
$$
Indeed all entries of the blocks are $O(N^{-1/2})$ by (1).
For the last line use the linear estimate on every coordinate
before taking norms. The remaining tail of the series in (2) is
$$
 bWD\, W(I-DW)^{-1}DWc=O(N^{2\gamma} k^2/N^2)
$$
since the inverse has norm at most two. Multiplying these bounds by
$\sqrt n$ gives $o(n^{-\alpha})$ uniformly. The change of scale
from $\sqrt N$ to $\sqrt n$ costs $O(k/N)$ in the scaled entries.
Together with (1) this proves the first assertion, with a strict
power saving. In particular we may use the same construction with
a fixed $\alpha'>\alpha$ still below $7/29$.

## 4. Rounding to the three vertices

Take such a unitary with error at most $\eta=n^{-\alpha'}$.
The triangle $\operatorname{conv}\mu_3$ contains the disk of radius
$1/2$ about zero. By convexity each entry of
$$
 M=\sqrt n\,U/(1+2\eta)
$$
lies in this triangle. Choose the entries of $H$ independently from
the three vertices with the corresponding barycentric probabilities,
so $\mathbb E H=M$. The entries of $E=H-M$ are centered, bounded
by two, and have variance $1-|M_{ij}|^2=O(\eta)$.

For any fixed positive integer $r$,
$$
 \mathbb E\operatorname{tr}((EE^*)^r)
       \le C_r n(n\eta)^r .
$$
Indeed a term is a closed alternating walk through row and column
indices of length $2r$. Each distinct edge must occur at least twice
for a nonzero expectation. With $l\le r$ distinct edges there are
at most $l+1$ vertices by connectedness. There are boundedly many
patterns for fixed $r$, at most $n^{l+1}$ labellings per pattern,
and the expectation has modulus $O_r(\eta^l)$ by independence and
the variance bound. Sum using $n\eta\ge1$.

Choose a realization no larger than this expectation in trace.
It satisfies
$$
 \|H/\sqrt n-U\|_{\rm op}
 \le C_r^{1/(2r)} n^{1/(2r)}\eta^{1/2}+2\eta .
$$
Taking $1/r<\alpha'-\alpha$ gives the desired bound.
