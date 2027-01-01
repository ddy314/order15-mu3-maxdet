# A lower bound on edits inside a bordered Hadamard core

Let $F$ be any $m$-square Hadamard matrix over the third roots
of unity. Let $H$ be ternary of order $n=m+d$ with $d\ge1$ fixed.
After choosing and ordering $m$ rows and columns of $H$, compare
their common square to $F$ in the given coordinates. Let $t$ be the
number of differences. If $Q(H)=o(n^2)$, then
$$
t\ \ge\ \left(\sqrt{d/3}-o(1)\right)m\log m.
$$
This applies in particular to the elementary abelian Fourier core
and $d=6$. The conclusion is uniform in the choice of the core.
It does not require an obstruction to the existence of a Hadamard
matrix at the larger order. Here $Q(H)=\tfrac12\|HH^*-nI\|_F^2$. This condition is equivalent
to the absolute determinant approaching $n^{n/2}$ in ratio. In fact,
if the Gram eigenvalues divided by $n$ are $1+x_i$, then
$\sum_i x_i^2=2Q(H)/n^2$ and the negative log of the squared
determinant ratio is $\sum_i (x_i-\log(1+x_i))$. Either sum tending
to zero forces $\max_i|x_i|\to0$, where the summands are comparable.

The change of coordinates that gives the logarithm is to analyze
all $n$ rows in the original $m$-row basis. For **each** cutoff
$k$, the $k$ most edited rows together with the $d$ new rows have
at least $d$ directions missing from the first $k$ basis vectors.
This forces the entire tail of the edit distribution to be large.

## A finite inequality for the tail

Write $r_1\ge\cdots\ge r_m$ for the row edit counts, applying the
same row permutation to $F$. For $0\le k<m$ one has
$$
\sqrt{3(k+d)}\,\bigg(\sum_{i>k}r_i^2\bigg)^{1/2}
\ \ge\
\sqrt{d\big(nm-m\sqrt{2Q(H)}-md(k+d)\big)_+}
-\sqrt{2Q(H)}-d\sqrt{(k+d)(m-k)}. \tag{1}
$$
The same inequality holds for sorted column edit counts.

To prove it partition the rows into $P$ consisting of the first
$k$ and the $d$ border rows, and $R$ consisting of the remaining
$m-k$. Write $H=[A\ B]$ with the border columns last. Test the rows
in $P$ against the old basis by forming $Z=A_P F^*$. Then
$$
ZZ^*=mA_PA_P^*
=m\big((HH^*)_{P,P}-B_P B_P^*\big)
\succeq m\big(n-\sqrt{2Q(H)}-d(k+d)\big)I .
$$
Here $\|B_P\|_F^2=d(k+d)$ and $\|HH^*-nI\|_F^2=2Q(H)$.
The first $k$ columns of $Z$ have a left nullspace of dimension
at least $d$. Compressing to this subspace shows that the squared
Frobenius norm of $Z_{*,R}$ is at least the positive part of the
displayed scalar times $d$. On the other hand,
$$
Z_{*,R}=(HH^*)_{P,R}-B_P B_R^*+A_P(F_R-A_R)^* .
$$
The first term costs at most $\sqrt{2Q(H)}$ in Frobenius norm.
Each entry of the second has modulus at most $d$. Each entry in
column $i$ of the third has modulus at most $\sqrt3\,r_i$ by the
triangle inequality. This proves (1).

## Summing without losing a logarithm

Put $K=\lfloor m/\log m\rfloor$. Uniformly for $0\le k<K$, (1)
gives, for a common $c_m=\sqrt{d/3}-o(1)>0$,
$$
\sum_{i>k}(r_i/m)^2\ge \frac{c_m^2}{k+d}.
$$
In particular $r_K>0$. Define
$$
w_i=\frac{m}{r_{\min(i,K)}}\quad(1\le i\le m),\qquad w_0=0 .
$$
These weights are nondecreasing. Summing by parts gives
$$
\begin{aligned}
t/m&\ge \sum_i w_i(r_i/m)^2\\
&=\sum_{k=0}^{K-1}(w_{k+1}-w_k)\sum_{i>k}(r_i/m)^2\\
&\ge c_m^2\sum_{i=1}^K\frac{w_i}{(i-1+d)(i+d)} .
\end{aligned}
$$
In the last line the omitted endpoint term is nonnegative.
Since $\sum_{i\le K}1/w_i\le t/m$, Cauchy–Schwarz yields
$$
t/m\ge c_m\sum_{i=1}^K\frac1{\sqrt{(i-1+d)(i+d)}}
=(\sqrt{d/3}-o(1))\log m .
$$
This proves the bound. In particular even a bounded number of
completely rebuilt rows or columns cannot suffice. Whether the order $m\log m$ can be attained remains open here.
