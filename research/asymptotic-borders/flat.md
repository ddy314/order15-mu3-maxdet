# Unitary matrices uniformly close to third roots

**Theorem.** For each fixed $0<\alpha<1/2$ and every sufficiently
large integer $n$ there exist

* a unitary $U$ of order $n$ with first column $\mathbf1/\sqrt n$
  and $\max_{i,j}\operatorname{dist}(\sqrt n\,U_{ij},\mu_3)\le n^{-\alpha}$,
* a matrix $H$ over $\mu_3$ of order $n$ with
  $\|H/\sqrt n-U\|_{\rm op}\le n^{-\alpha/2}$.

Here $\mu_3=\{1,\omega,\omega^2\}$ with $\omega=\exp(2\pi i/3)$.
In particular **all** singular values of $H/\sqrt n$ lie in
$[1-n^{-\alpha/2},1+n^{-\alpha/2}]$. Thus the least possible
condition number tends to one. As the squared singular values
have sum $n$, the same $H$ satisfies
$$
 \log\frac{n^{n/2}}{|\det H|}=O(n^{1-\alpha})
$$
by expanding the logarithm about one. The [determinant bound
for every order](all-orders.md) is stronger and may use another
matrix. The [construction by chains](chains.md) gives a
subpolynomial bound on log loss and a weaker bound on the
singular-value error simultaneously.

For the real sign analogue see
[Alexeev, Jasper and Mixon, Theorems 1 and 2](https://arxiv.org/pdf/2511.14653#page=2).
We round an exactly unitary matrix. The [ternary existence theorem](inflation.md)
provides a matrix very close in size. A unitary map from the deleted
outputs back to the deleted inputs changes its order.

## 1. Changing the order without losing unitarity

Choose a ternary Hadamard order $N\ge n$ with $k=N-n=n^{o(1)}$
when $k>0$, using (2) of the existence theorem. Take a ternary
Hadamard matrix of order $N$ divided by $\sqrt N$. If $k=0$
we may dephase its first column and use it directly. Otherwise
write the unitary matrix in blocks
$$
 Z=\begin{pmatrix}A&B\\ C&D\end{pmatrix}
$$
with $D$ of order $k$. Since $\|D\|_{\rm op}\le k/\sqrt N=o(1)$,
we may form
$$
 U_0=A+B(I-D)^{-1}C.
$$
For any input $x$, put $y=(I-D)^{-1}Cx$. Then $Z$ takes
$(x,y)$ to $(U_0x,y)$. Preservation of squared norms gives
$\|U_0x\|=\|x\|$.

Every row of $B$ and every column of $C$ has norm $\sqrt{k/N}$,
and $\|(I-D)^{-1}\|_{\rm op}\le2$ eventually. Thus each entry
of $U_0-A$ has modulus at most $2k/N$. Changing the scale from
$\sqrt N$ to $\sqrt n$ costs $O(k/N)$ in the scaled entries.
Consequently each entry of $\sqrt n\,U_0$ is within
$\eta=O(k/\sqrt n)=n^{-1/2+o(1)}$ of a third root.

## 2. Fixing a column

Multiply the rows by third roots to make the first column $v$
close to $z=\mathbf1/\sqrt n$ in every coordinate. Then
$z^*v=1+O(\eta)$. Multiply that column by a phase $1+O(\eta)$
to make $c=z^*v$ positive and real. For every other column $g$,
$|z^*g|=|(z-v)^*g|=O(\eta)$ by Cauchy–Schwarz.

Rotate $v$ to $z$ in their plane, fixing its orthogonal complement.
If $c<1$ the other unit vector of the plane is
$(z-cv)/\sqrt{1-c^2}$. Substituting the two-dimensional rotation
shows that $g$ changes by
$$
 -\frac{z+v}{1+c}\ z^*g .
$$
This is also zero if $v=z$. Thus each entry changes by
$O(\eta/\sqrt n)$. The resulting unitary proves the first
assertion with any exponent strictly below $1/2$.

## 3. Rounding to the three vertices

Fix $\alpha<\alpha'<1/2$. Take such a unitary with error at most $\eta=n^{-\alpha'}$.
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
