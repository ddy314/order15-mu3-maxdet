# A uniform gap below the three ternary determinant bounds

Let $H$ be of order $n\ge26$ over the third roots of unity.
Use the [balanced four-block determinant](ehlich.md) $F_4$.
The three upper bounds on the **squared** determinant are
$$
 B_n=
 \begin{cases}
  n^n & n\equiv0\bmod3,\\
  (2n-1)(n-1)^{n-1} & n\equiv1\bmod3,\\
  F_4 & n\equiv2\bmod3.
 \end{cases}
$$

**Theorem.** There is an absolute $c>0$ such that
$$
                 |\det H|^2=B_n
         \qquad\text{or}\qquad
                 |\det H|^2\le e^{-c/n} B_n.                  \tag{1}
$$
In the four-block case the second alternative holds whenever
$4\nmid n$ or either [norm test](ehlich.md) fails. In the
one-block case it holds whenever $2n-1$ is not an Eisenstein
norm. At equality the two phase normalizations give
$G=K=(n-1)I+J$, so $H$ acts on the constant line
by an Eisenstein integer of norm $2n-1$.

Already in the four-block case the scale $1/n$ is best possible.
At the orders $n=12q^2+2$, $q=3^a\ge27$, of the
[four-block construction](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/e777a624742b412d0b7db99263ef97375901894b/research/asymptotic-borders/four-block-limit.md),
the maximum squared determinant has logarithmic gap $\Theta(1/n)$
from $F_4$. Indeed equality is excluded by $4\nmid n$, and
the example there has squared determinant $(1029/256)(n-2)^n$.
Its gap is
$$
       \log\frac{F_4}{(1029/256)(n-2)^n}
             =\frac{40}{21n}+O(n^{-2}).
$$
To verify the expansion, rounding four equal sizes costs
$O(n^{-2})$ in log determinant by the fixed-sum quadratic
formula. With $\alpha=1-2/n$ the remaining expression is
$-4\log\alpha+3\log(1-8/(7n))+\log(1-8/(3n))$.
At multiples of three a more precise
[second determinant result](low-energy.md) is available.

## 1. Small determinant loss implies sparse Gram errors

Assume for contradiction there is a sequence with
$$
         n\to\infty,\qquad 0<g=\log(B_n/|\det H|^2)=o(1/n).
$$
The finitely many smaller orders cause no difficulty, since
their alphabets are finite. We may fix the residue class.
Use the two Grams $G=HH^*$ and $K=H^*H$. When $3\nmid n$,
normalize phases as in [Section 5 of the finite bound](ehlich.md),
so entries of both Grams belong to $n+3\mathbb Z[\omega]$.

We will use representations
$$
 G=aI+X_0 W X_0^*+E,\qquad
 K=aI+Y_0 W Y_0^*+F
$$
in which $X_0,Y_0$ are matrices of unnormalized part indicators.
The key estimate is
$$
             \|E\|_F^2+\|F\|_F^2=O(n^2g)=o(n).               \tag{2}
$$

**Four parts.** If $n\equiv2\bmod3$, take $a=n-2$ and
$W=3I_4-J_4$. By (1) of [quantitative stability](ehlich-modulus.md)
there are row and column partitions giving (2), each part of
size $n/4+o(\sqrt n)$.

**One part.** If $n\equiv1\bmod3$, take $a=n-1$ and $W=(1)$.
We give a direct stability estimate. Put
$$
    t^2=\frac{\|G-nI\|_F^2}{n(n-1)}\ge1,\qquad
    f(t)=(n+(n-1)t)(n-t)^{n-1}.
$$
Then $\det G\le f(t)$. Indeed $t<n$ by positive definiteness.
The eigenvalues have the same first two power sums as
$n+(n-1)t,n-t,\ldots,n-t$. Their maximum is at most
$n+(n-1)t$ by Cauchy applied to all other deviations from $n$.
Quadratic interpolation of $\log x$ at $n-t$ with its
derivative there and at $n+(n-1)t$ with its value there gives
a majorant up to that maximum, since the third derivative is
positive. Summing proves the assertion.

The function $f$ decreases for $0<t<n$ and
$$
 -\frac{d}{dv}\log f(\sqrt v)
 =\frac{n(n-1)}{2(n-\sqrt v)(n+(n-1)\sqrt v)}\ge\frac1{12}
              \quad(1\le v\le4).
$$
Thus $g\to0$ forces $t<2$ eventually and $t^2-1\le12g$.
For each off-diagonal entry $1+z$, either $z=0$ or
$|z|\ge3$, so $|1+z|^2-1\ge |z|^2/3$. Summing gives
$\|E\|_F^2\le36n(n-1)g$, and the same holds on the other side.

**No parts.** If $3\mid n$, take $a=n$ and empty indicator
matrices. Write the eigenvalues of $G/n$ as $1+x_i$. Then
$\sum(x_i-\log(1+x_i))=g$, so $\max_i|x_i|=o(1)$ and
$\sum_i x_i^2=O(g)$. This proves (2) also in this case.

Every nonzero error is a nonzero Eisenstein integer.
Thus $E,F$ have only $o(n)$ nonzero entries each. Write $I$ for
the set of nonzero rows of $E$ and $J$ for the set of nonzero
columns of $F$, of sizes $r,s$, respectively.
The singular values of $H$ are bounded above and below by
positive constants times $\sqrt n$ by the displayed Gram
approximations.

## 2. The action on the parts

When parts are present let $X,Y$ denote the normalized part indicators. All row sums
of all blocks of $H$ are $O(\sqrt n)$, uniformly even
on the exceptional rows. To see this, put
$D_Y=Y_0^*Y_0$ and $M_Y=\sqrt{D_Y} W\sqrt{D_Y}$. The identity
$GH=HK$ gives
$$
             X_0 W X_0^* H+EH=H Y_0 W Y_0^*+HF.                \tag{3}
$$
Multiplying on the right by $Y$ and projecting off $X$ gives
$$
 (I-XX^*)HY=(I-XX^*)(EH-HF)Y M_Y^{-1}.
$$
Since $W$ is invertible, $\|M_Y^{-1}\|_{\rm op}=O(1/n)$.
The right side is $o(1)$ in Frobenius norm. Each row of
$XX^*HY$ has norm $O(1)$ by the operator norm of $H$ and the
$O(1/\sqrt n)$ row norms of $X$. Thus each entry of $HY$ is
bounded, proving the row sum assertion. By transposition and
conjugation the same is true for block column sums.

## 3. Sparse errors cannot intertwine

Call the indices outside $I$ and $J$ clean rows and clean columns.
First suppose parts are present. Every part contains clean indices. On a clean row and a clean
column, the two error terms in (3) vanish. For two clean columns
$j,j'$ in the same part the term $H Y_0 W Y_0^*$ agrees there.
Taking one clean row in each part therefore gives
$$
           W X_0^* H_{\cdot j}= W X_0^* H_{\cdot j'} .
$$
It follows that $X_0^* H_{\cdot j}= X_0^* H_{\cdot j'}$.
Returning to (3), for **every** row $i$ we obtain
$$
               (EH)_{ij}=(EH)_{ij'} .
$$
Thus on the clean columns each row of $EH$ is constant within
each part. When there are no parts, $EH=HF$ vanishes on clean
columns. In this case use $Y$ with no columns, so $zY=0$ for
every row $z$.

Suppose either error is nonzero. Interchange the two sides if
necessary so that $r\ge s$ and $r>0$. Fix $i\in I$ and write
$v=E_{i,\cdot}$ and $d=|\operatorname{supp}v|$. Put $z=vH$.
We have
$$
 \|z\|^2\ge c_1 n\|v\|^2,\qquad
 \|z_J\|^2\le sd\|v\|^2,\qquad
 \|zY\|^2\le C_1 d\|v\|^2 .
$$
The first bound uses the least singular value, the second the
unit-modulus alphabet, and the third the uniform entry bound
on $HY$. The vector $z$ is constant on each part after the
$s$ exceptional columns are removed. Each part retains at least
half its indices, so by summing over the parts
$$
 \|z_{J^c}\|^2\le 2\|z_{J^c}Y_{J^c,\cdot}\|^2
       \le 4\big(\|zY\|^2+\|z_J\|^2\big).
$$
Both sides of the first inequality vanish in the case of no
parts. Hence $(s+1)d\ge c_2 n$ for an absolute positive $c_2$.
Summing over $i\in I$ gives
$$
             |\operatorname{supp}E|\ge \frac{c_2 n r}{s+1}
                          \ge c_2 n/2 ,
$$
contrary to sparsity. Both Gram errors vanish.

## 4. Exact labels and the integer lattice

For zero or one part the vanishing of the errors already gives
$g=0$. Consider the four-part case. With no exceptional indices,
the comparison of columns in Section 3 and its adjoint show that every block of $H$ has
constant row sums and constant column sums. In a block with
$u$ rows and $v$ columns write these as $z,w$ respectively.
Since $uz=vw$,
$$
 |z-w|\le |u-v|\,|z|/v=o(1)
$$
by the part sizes and the row bound of Section 2.
The Eisenstein lattice has minimum distance one, so $z=w$.
Thus any block with nonzero sums has equal dimensions.

In the matrix of block sums any two rows have a common nonzero
column. Indeed $H$ maps vectors constant on column parts to
vectors constant on row parts, and its adjoint preserves the
reverse relation. Thus
$$
 (X^*HY)(X^*HY)^*=X^*GX,
$$
whose off-diagonal entries are minus the square roots of the
products of the two corresponding row-part sizes. The support
of $X^*HY$ is exactly the support of the matrix of block sums.
It follows that all four row-part sizes are equal, and the same
holds for the columns. Consequently $G$ is an exact balanced
prototype and $g=0$, the required contradiction.

## 5. A single change at an exact factor

Whenever equality is possible in any of the three classes,
changing any one entry to either other letter gives
$$
            \log\frac{B_n}{|\det H_{\rm new}|^2}
                      =\frac3n+O(n^{-3/2}).                   \tag{4}
$$
Thus the scale in (1) is also forced along any unbounded
family of exact factors.

After normalization, the exact factor has $E=F=0$ and the
blocks have equal sizes within each class. In particular the
argument of Section 2 gives $HY=XX^*HY$ and every entry of
$HY$ is bounded, uniformly in $n$. On the orthogonal complement
of the column indicators $K^{-1}$ is $a^{-1}I$, so
$$
        H^{-1}=K^{-1}H^*
            =a^{-1}H^*+Y M (HY)^*,\qquad
              \|M\|_{\rm op}=O(1/n).
$$
This follows by restricting $K^{-1}-a^{-1}I$ to the part
constants, whose number is at most four. For the Hadamard case
the last term is zero. The entries of $Y$ are $O(n^{-1/2})$,
hence $H_{ij}(H^{-1})_{ji}=1/n+O(n^{-3/2})$.
The rank-one determinant identity for a change by a factor
$\zeta\in\{\omega,\omega^2\}$ gives a determinant multiplier
$1+(\zeta-1)H_{ij}(H^{-1})_{ji}$. Taking logarithms and using
$\operatorname{Re}(\zeta-1)=-3/2$ proves (4).
