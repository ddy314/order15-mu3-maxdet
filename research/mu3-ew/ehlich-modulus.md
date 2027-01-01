# Sharp quantitative stability at four blocks

Use the continuous Hermitian class and the balanced determinant
$F_4$ of [the finite bound](ehlich.md). Write $C(\mathcal P)$
for $(n-2)I-J+3\bigoplus_{P\in\mathcal P}J_P$.
The [qualitative theorem](ehlich-stability.md) allows us to work in
a neighbourhood of four equal parts. We now obtain estimates for
the **finite-order** gap, without an additive error.

**Theorem.** There are absolute constants $c_0,C>0$ such that
for all sufficiently large $n$, if
$$
                 g=\log(F_4/\det G)\le c_0 ,
$$
there is a four-part partition $\mathcal P$ with sizes
$s_1\ge\cdots\ge s_4$ satisfying
$$
 \frac{\|G-C(\mathcal P)\|_F^2}{n^2}
 +\sum_{a=1}^4 \left(\frac{s_a-s_a^*}{n}\right)^2\le Cg,
 \tag{1}
$$
where $s_a^*$ are the balanced sizes in decreasing order.
In particular a balanced partition $\mathcal P_*$ satisfies
$$
           \frac{\|G-C(\mathcal P_*)\|_F}{n}\le C' g^{1/4}.    \tag{2}
$$
Both exponents are sharp for the continuous class.

We prove uniform estimates along arbitrary sequences with
$n\to\infty$ and $g\to0$. This suffices by contradiction.
Write $A=G-(n-2)I$, $\alpha=1-2/n$, so we compare log determinants
of $\alpha I+A/n$. For a four-part labelling let $A_0$ have entries
two within parts, including on the diagonal, and $-1$ elsewhere.
Initially choose labels minimizing
$$
                    \delta=\|A-A_0\|_F/n.
$$
The qualitative theorem gives $\delta=o(1)$ and the proportions
of these labels are $1/4+o(1)$. Indeed their same-part indicator
differs on $o(n^2)$ pairs from a balanced one. Within each balanced
part all but $o(n)$ vertices must have the same label, and these
four dominant labels must be distinct.

## 1. The cost of one arbitrary row against four equal parts

Let $a^k$ be the four-entry row with two in position $k$ and
$-1$ elsewhere. Write
$$
 B_0=\frac{12}7 I_4-\frac{16}{21}J_4,\qquad b=\frac{20}{21}.
$$
Thus the diagonal of $B_0$ is $b$. Let $X_j$, $1\le j\le4$, be
independent complex variables with finite second moments, each
taking only allowed values, and let $z_j=\mathbb E X_j$.
Put
$$
 \tau=\frac14\sum_j\mathbb E |X_j|^2-\frac1{16}z B_0 z^* .
$$
There is an absolute $\kappa>0$ such that
$$
 \tau\ge\frac{22}{21}
       +\kappa\min_k\mathbb E\|X-a^k\|^2 .                     \tag{3}
$$
Indeed independence gives
$$
 \tau=\mathbb E\frac{3\sum_j|X_j|^2+|\sum_j X_j|^2}{21}
                  +\frac5{84}\sum_j\operatorname{Var}(X_j).
$$
The quotient inside the expectation, evaluated at a fixed row $x$,
exceeds $22/21$ by at least a positive constant times
$\min_k\|x-a^k\|^2$. When just one entry $v$ has modulus at least
two, the numerator of the excess is
$$
 4|v|^2-6\operatorname{Re}v-4
 =\tfrac32|v-2|^2+\tfrac52(|v|^2-4).
$$
With no large entries the numerator is six. With at least two it
is at least $3\|x\|^2-22$, and $\|x\|^2\ge10$.
To pass to a single fixed prototype, use
$$
 \min_k\mathbb E\|X-a^k\|^2
 =\sum_j\operatorname{Var}(X_j)+\min_k\|z-a^k\|^2
 \le 3\sum_j\operatorname{Var}(X_j)
             +2\mathbb E\min_k\|X-a^k\|^2.
$$
This proves (3), with equality at a deterministic prototype.

## 2. Separate the rows with large errors

Let $\epsilon$ be $\delta+1/n$ plus the maximum absolute deviation
of an initial part proportion from $1/4$. Call row $i$ good if
$$
       n^{-1}\sum_j|A_{ij}-(A_0)_{ij}|^2\le\eta^2,
       \qquad \eta=\epsilon^{1/4}.
$$
Write $I$ for the good set and $J$ for the other $r$ indices.
Then
$$
 r/n\le\delta^2/\sqrt\epsilon,\qquad
 (r/n)^2+\epsilon r/n=o(\delta^2).                              \tag{4}
$$
All estimates with a factor $\delta^2$ are read as zero when
$\delta=0$, in which case only the part-size comparison is needed.

Keep the labels on $I$. For each $i\in J$ independently choose
a new label minimizing the right-hand distance in (3), taking
$X_j$ to be a uniform entry of row $i$ on good part $j$, sampled
independently for each part. Denote by $A_*$ the prototype array
of the new labels. Its proportions are still $1/4+O(\epsilon)$.
Write $A'$ for $A_*$ with the $I$-by-$I$ submatrix replaced by
that of $A$. For any of these arrays write
$$
                   \Phi(D)=\log\det(\alpha I+D/n).
$$
The corresponding normalized matrices are uniformly positive
definite. Indeed they differ by $o(1)$ in operator norm from
the initial prototype, whose limiting exceptional eigenvalues
are $7/4,7/4,7/4,3/4$.

We claim
$$
 \Phi(A')-\Phi(A)\ge
 c_1 n^{-2}\left(\|(A-A_*)_{JI}\|_F^2+
                       \|(A-A_*)_{JJ}\|_F^2\right)-o(\delta^2)
 \tag{5}
$$
for an absolute $c_1>0$.

To see this, set $R_I=(\alpha I+A_{II}/n)^{-1}$.
For a row $x$ on $I$, put $q(x)=x R_I x^*/n$.
Let $X_j$ sample its four good parts as above.
Uniformly in $x$,
$$
                 q(x)=\tau+O(\epsilon)\|x\|^2/n .               \tag{6}
$$
In fact, writing $U$ for the normalized part indicators on $I$,
the matrix before inversion is
$I+U(3I_4-J_4)U^*/4+O_{\rm op}(\epsilon)$,
by (4) and the Frobenius bound on the good submatrix error.
Its inverse is $I-U B_0 U^*/4+O_{\rm op}(\epsilon)$ by direct
multiplication. The four good sizes divided by $n$ are
$1/4+O(\epsilon)$. Substituting them gives (6), with the errors
controlled by the second moments. Applying (3) and (6) to row
$i$ and its chosen prototype and summing gives
$$
 \frac1n\sum_{i\in J}\big(q(A_{iI})-q((A_*)_{iI})\big)
 \ge c_2 n^{-2}\|(A-A_*)_{JI}\|_F^2-o(\delta^2).
 \tag{7}
$$
Indeed the total error is
$O(\epsilon(r/n+\delta^2))$ using the initial labels to bound
$\|A_{JI}/n\|_F^2$.

The Schur complement on $J$ for $A$ is
$$
 S=\alpha I_r+A_{JJ}/n-A_{JI}R_I A_{IJ}/n^2 .
$$
Let $S'$ be the corresponding matrix for $A'$. Each entry of
$S'-I_r$ is $O(1/n)$ since all the prototype rows are bounded
and the inverse has bounded norm. Therefore
$\log\det S'=\operatorname{tr}(S'-I_r)+O((r/n)^2)$.
The trace difference $\operatorname{tr}(S'-S)$ equals the left
side of (7). Also
$$
 \log\det S\le\operatorname{tr}(S-I_r)-c_3\|S-I_r\|_F^2
$$
for a fixed $c_3>0$ since the eigenvalues are bounded above.
Finally
$$
 \|S-I_r-(A-A_*)_{JJ}/n\|_F=O(r/n+\delta^2),
$$
by the prototype entry bound and
$\|A_{JI}R_I A_{IJ}/n^2\|_F=O(r/n+\delta^2)$.
The square of this error is $o(\delta^2)$ by (4).
These estimates prove (5).

## 3. Taylor expansion on the good rows

Now put $E=A'-A_*$, $X=E/n$ and $R=(\alpha I+A_*/n)^{-1}$.
Let $U$ contain the four normalized indicators of the new labels
on the whole set, and let $\Pi=UU^*$. We have
$$
 R=\alpha^{-1}I-M,\qquad M=U(B_0/4+o(1))U^* .
$$
The middle matrix is real symmetric, so $nM_{ij}=b+o(1)$
within parts and $nM_{ij}=-16/21+o(1)$ between parts.
Moreover $\|M\|_{\rm op}=3/7+o(1)$. Taylor expansion gives
$$
 \Phi(A_*)-\Phi(A')
 =\frac1{n^2}\sum_{i,j}nM_{ij}\operatorname{Re}E_{ij}
   +\tfrac12\operatorname{tr}(RXRX)+o(\|X\|_F^2).               \tag{8}
$$
Here $\operatorname{tr}X=0$ and $\|X\|_F\le\delta$.

Let $Y$ be the purely imaginary part $i\operatorname{Im}X_{ij}$
within parts, zero between parts, and let $Z=X-Y$.
Thus $\|X\|_F^2=\|Y\|_F^2+\|Z\|_F^2$. Set
$$
 P=n^{-2}\sum_{\text{within}}(\operatorname{Re}E_{ij})_+ .
$$
The linear term in (8) is bounded below by
$$
 -(5/21+o(1))\|Y\|_F^2-(20/63+o(1))\|Z\|_F^2+(b+o(1))P .
 \tag{9}
$$
Indeed within a part, $|2+E_{ij}|\ge2$ implies
$\operatorname{Re}E_{ij}\ge-|E_{ij}|^2/4$.
The other within-part possibility is $E_{ij}=-3$,
which contributes only to $Z$. Between parts, writing $v=E_{ij}$,
either $v=0$ or $|v-1|\ge2$, whence
$\operatorname{Re}v\le|v|^2/3$. For $|v|\le3$ this follows
from $\operatorname{Re}v\le(|v|^2-3)/2$, and otherwise from
$\operatorname{Re}v\le |v|$.

The useful distinction between the two perturbations is
$$
 \Pi Y\Pi=0,\quad \|\Pi Y\|_F^2\le\tfrac12\|Y\|_F^2,\qquad
 \|\Pi Z\|_F^2=o(\|X\|_F^2+P).
 \tag{10}
$$
The first two follow from skew-symmetry of the imaginary part in
each diagonal block and Hermitian symmetry of $Y$.
For the last one put $a_j=n^{-1}\sum_i|E_{ij}|^2$ and
$p_j=n^{-1}\sum_{i\text{ in the part of }j}
(\operatorname{Re}E_{ij})_+$. Since $E$ is supported on good
rows and columns, $a_j\le\eta^2$ and $p_j\le\eta$.
Negative real errors within parts have absolute value at most
$|E_{ij}|^2$ by the preceding inequalities, while each nonzero
error between parts has modulus at least one. Thus
$\sum_i |Z_{ij}|\le a_j+p_j$. Projecting onto four part
indicators of sizes comparable to $n$ gives
$$
 \|\Pi Z\|_F^2\le O(1)n^{-1}\sum_j(a_j+p_j)^2
       \le O(\eta)(\|X\|_F^2+P).
$$

Expanding $R=\alpha^{-1}I-M$, we deduce
$$
 \tfrac12\operatorname{tr}(RXRX)
 \ge \tfrac12\|X\|_F^2-\tfrac3{14}\|Y\|_F^2
                                -o(\|X\|_F^2+P).
$$
In detail, $|\operatorname{tr}(MX^2)|\le
\|M\|_{\rm op}\|\Pi X\|_F^2$, and
$|\operatorname{tr}(MXMX)|\le
\|M\|_{\rm op}^2\|\Pi X\Pi\|_F^2$. By (10),
$\|\Pi X\|_F^2\le\|Y\|_F^2/2+o(\|X\|_F^2+P)$ and
$\|\Pi X\Pi\|_F^2=o(\|X\|_F^2+P)$. The expansion uses
the coefficients $\alpha^{-2}/2,-\alpha^{-1},1/2$ on
$\|X\|_F^2,\operatorname{tr}(MX^2),\operatorname{tr}(MXMX)$,
respectively.
Combining with (9), the limiting coefficient of $\|Y\|_F^2$
is at least $1/2-3/14-5/21=1/21$, and that of $\|Z\|_F^2$
is at least $1/2-20/63>0$. Thus
$$
                  \Phi(A_*)-\Phi(A')\ge c_4\|X\|_F^2            \tag{11}
$$
for an absolute $c_4>0$.

## 4. The exact finite-order gap and sharpness

Adding (5) and (11) gives
$$
 \Phi(A_*)-\Phi(A)
    \ge c_5\|A-A_*\|_F^2/n^2-o(\delta^2).
$$
By the initial choice $\|A-A_*\|_F/n\ge\delta$, so the last term
can be absorbed. Use the new labels for $\mathcal P$.

It remains to compare the new sizes with their balanced values.
Write $w_j=s_j/n$. By the determinant formula in Section 1 of
[the finite bound](ehlich.md), the normalized determinant of the
prototype equals
$$
 \alpha^{n-4}\prod_j(\alpha+3w_j)
               \left(1-\sum_j\frac{w_j}{\alpha+3w_j}\right).
$$
At fixed sum of two sizes the coefficient of their product
in proportion units is
$$
 3\alpha^{n-4}
 \prod_{\mathrm{rest}}(\alpha+3w_j)
 \left(1-3\sum_{\mathrm{rest}}\frac{w_j}{\alpha+3w_j}\right).
$$
It stays bounded above and below by positive constants near four
equal parts, since the inner sum tends to $2/7$. Transferring
one vertex from a largest part to a smallest until balanced
therefore gives a determinant gain comparable to
$$
 n^{-2}\left(\sum s_j^2-\sum (s_j^*)^2\right).
$$
Indeed the increase in the product is half the decrease in
the sum of the two squares. This comparison also holds for the
logarithm since the normalized determinants tend to a positive
constant. The difference of sums of squares is at least
$\sum (s_j-s_j^*)^2$. To see this, the sum of the largest
$r=n\bmod4$ sizes is at least $r\lceil n/4\rceil$.
Otherwise the $r$-th size would be at most $\lfloor n/4\rfloor$
and all four would sum to less than $n$. The assertion is
automatic for $r=0$. Hence
$\sum s_j^*(s_j-s_j^*)=\sum_{j\le r}(s_j-s_j^*)\ge0$.
This proves (1). Moving $O(n\sqrt g)$ vertices to balance the
parts changes only $O(n^2\sqrt g)$ bounded entries, proving (2).

For sharpness, take $4\mid n$ and part sizes
$n/4+h,n/4-h,n/4,n/4$ with $1\le h=o(n)$.
The gap is comparable to $h^2/n^2$. Each vertex of the largest
part has at least $h$ former part-mates outside its new part
under any balanced labelling, so the squared Frobenius distance
to every balanced prototype is $\Omega(nh)$.
This gives the exponent in (2) and the order of the size error.
For the unbalanced Gram distance in (1), start from the balanced
matrix and change a single symmetric pair within one part
from two to $-1$. This remains positive definite for large $n$.
The gap is $O(n^{-2})$ by the log determinant expansion (8),
since the linear term has two bounded summands and
$\|X\|_F^2=18/n^2$. It is not a prototype because the large pairs
are no longer a union of cliques. Thus its distance from every
prototype is at least a fixed positive constant.
