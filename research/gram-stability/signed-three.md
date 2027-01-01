# A noncompletable ternary family with only three missing rows

Let $l>1$ admit a ternary Hadamard matrix, for instance a power
of three, and put $n=9l$. There is a ternary matrix $B$ consisting
of $n-3$ mutually orthogonal rows of length $n$ for which, up to
column order,
$$
 nI-B^*B=3I_3\otimes ss^*,\qquad
 s=(\underbrace{-1,\ldots,-1}_{3},
       \underbrace{1,\ldots,1}_{3(l-1)})^T.                  \tag{1}
$$
Thus all the columns of $B$ have one exponent-sum colour, since
all pairings of distinct columns are divisible by three.
There is no ternary completion. In any completion the last three
rows would have column inner product $-3$ at two positions from
opposite signs of one group. This is impossible for vectors over
$\mu_3$. The ambient order does admit ternary Hadamard matrices.

The number of negative coordinates in each group stays fixed.
Indeed the construction supplies a completion by sixth roots in
which only 27 entries are negative third roots. Rounding the 27
entries to nearest third roots yields $X$ with
$$
 Q(X)=27(n-9),\qquad n-27\le d(X,\mathcal H_n)\le 9n.
$$
In particular $|\det X|/n^{n/2}\to1$. Compare the [completion criterion](completion.md)
and [sharp repair threshold](orthogonal-repair.md).

## 1. Two bases for one unitary

Let $\omega=\exp(2\pi i/3)$, $V=\mathbb F_3^2$ and define $Q_0$ by the table below, with
rows indexed by $a_1$ and columns by $a_2$ in order $0,1,2$.
$$
                  Q_0=\begin{pmatrix}0&1&0\\0&0&1\\0&0&1\end{pmatrix}.
$$
Write
$f_a(x)=\omega^{a\cdot x}$. Define a unitary $U$ acting on the right
by
$$
                       f_a U=-\omega^{Q_0(a)} f_a .
$$
For an affine line $b+\mathbb F_3 v$ let $q$ be the quadratic
coefficient of $Q_0(b+uv)$ as a function of $u$, namely
$q=-\sum_{u\in\mathbb F_3} Q_0(b+uv)$. When $q\ne0$, take
the following three rows in its Fourier span.
$$
       g_t(x)=\omega^{(b+tv)\cdot x-q(v\cdot x)^2},
                           \qquad t\in\mathbb F_3 .
$$
They are mutually orthogonal, since multiplication of all three
by the same phase function preserves inner products. Each $g_t U$
is also ternary. To check this put $\gamma=-q$ and
$\delta=\omega-\omega^2$, treating $\gamma$ as the sign $1$ or
$-1$. Fourier expansion on $\mathbb F_3$ gives
$$
           g_t=\frac{\gamma\delta}{3}
                      \sum_u \omega^{-\gamma(u-t)^2} f_{b+uv}.
$$
After applying $U$ the coefficient of $u^2$ in the exponent is
$q-\gamma=\gamma$ in $\mathbb F_3$. Completing the square therefore
contributes $\gamma\delta$ times a third root. The total prefactor
is $-(\gamma\delta)^2/3=1$.

The three horizontal lines in the table each have sum one.
Use their three bases to form a ternary Hadamard matrix $T$
for which $TU$ is also ternary. The last two columns have sums
one and two. Use their two bases and the three unchanged Fourier
rows $f_a$ from the first column $L=\{(t,0):t\in\mathbb F_3\}$
to form a second ternary Hadamard matrix $S$. Then $SU$ is
ternary except for those three rows indexed by $L$, which are
exactly the negatives of their original values.

## 2. Localizing the signs at arbitrary scale

Let $K$ be a ternary Hadamard of order $l$ with first row and
column all ones. Number its indices starting from zero. Form
$$
          Y[(a,i),(b,x)]=K_{ab}(S_a)_{ix},
          \qquad S_0=S,\quad S_a=T\text{ for }a\ne0.
$$
This is ternary Hadamard by summing first over $b$. On the right,
apply $U$ just on the first 9 columns, those with $b=0$.
The result $W$ is still a scaled unitary. Its only nonternary
entries are the first 9 positions of the three rows at $a=0$
indexed by $L$. Deleting those rows gives $B$.

In the three deleted rows the column at $(b,x)$ is
$$
           \varepsilon_b
             (\omega^{t x_1})_{t\in\mathbb F_3},
           \qquad \varepsilon_0=-1,\quad
                  \varepsilon_b=1\ (b\ne0).
$$
Grouping columns by $x_1$ gives (1).

To get $X$, multiply those negative entries of $W$ by $-\omega$.
The three rows keep their mutual orthogonality, and the other
$n-3$ rows are unchanged. By (1), the Gram on the first 9
columns of $B$ is $nI-3I_3\otimes J_3$ after grouping. The change
of the three rows on those columns has squared Frobenius norm
27 and is constant within each triple, so the squared norm of
its product with the adjoint of this subarray is $27(n-9)$.
This is exactly $Q(X)$. Any ternary Hadamard differs from $W$ in
at least $n$ entries by $nD=-H D^* W$ for $D=H-W$, applied at a
largest entry. This gives the lower distance bound. Comparison
with $Y$, which can differ only in the first 9 columns, gives
the upper bound.
