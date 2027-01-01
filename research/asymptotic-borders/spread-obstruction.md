# Exact optimization when the blocks depend on direction

The construction in the [main note](README.md) can be recovered
from a larger extremal problem. Fix positive integers $b,h$.
At each of the $N=q^2$ points of the affine plane over $\mathbb F_q$
put $b$ indices, and add $h$ more indices. Consider ternary matrices
$H$ of order $n=bN+h$ with just one restriction.

* For distinct points $x,y$, the block at $(x,y)$ is a matrix $T_s$
  depending only on their direction $s$.

In particular the same block occurs at $(y,x)$. All $T_s$ are free
ternary matrices. The diagonal blocks $F_x$, block column $U_x$
of width $h$, block row $V_x$ of height $h$, and corner $D$ of
size $h$ are arbitrary, with no constancy or orthogonality assumed.

**Theorem.** For $b=h=3$ and $q=2^{2r+1}$ sufficiently large,
the matrix (3) of the main note **minimizes energy and maximizes
absolute determinant** in this entire family. In particular the exact
minimum energy is
$$
 27(q^2+1)+45q^2(q-1).
$$
These are assertions within the family. They do not bound the
best construction outside it.

**General obstruction.** For every fixed $b,h>0$, if $n$ is odd
then $Q(H)=\Omega_{b,h}(q^3)$ in this family. Thus reaching linear
energy at odd orders requires another construction.

Both statements follow from an inverse result. Along any sequence
with $q\to\infty$ and $Q(H)=o(q^4)$, the direction blocks eventually
have to be Hadamard. Moreover, if $H$ is optimal in this family for
either objective, then $F_x,U_x,V_x$ must each be independent of $x$.
The proof first finds their typical values. It then shows that
replacing the exceptions by those values improves both objectives.

## 1. The missing subspace determines the border

All asymptotic estimates in the proof are for fixed $b,h$.
Suppose $Q(H)=o(q^4)$. Write $X$ for the principal part on the points,
$\mathcal U$ for the vertical stack of $U_x$ and $\mathcal V$ for the
horizontal concatenation of $V_x$. Put
$$
 A=\sum_s T_s,\qquad Z_x=F_x-A,\qquad
 M=\sum_s B_s\otimes T_s,\qquad X=M+\operatorname{diag}_x Z_x ,
$$
where $B_s$ is the matrix of parallel lines from the main note.
On constant block vectors $M$ acts by $qA$. On the space $W_s$
of functions constant on those parallel lines and of total sum zero
it acts, with the block coordinates included, by $qT_s$.
The dimensions $1,q-1,\ldots,q-1$ add to $N$.

We have $\|HH^*-nI\|_{\rm op}=o(N)$ and likewise on the column side.
Thus $\|H\|_{\rm op}=(\sqrt b+o(1))q$. Since
$q\|A\|_{\rm op}\le\|H\|_{\rm op}+b+\|A\|_{\rm op}$,
the matrices $A,Z_x$ are bounded. For any unit vector $v\in\mathbb C^b$
choose a unit $w\in W_s$ with $\mathcal U^*(w\otimes v)=0$.
This is possible once $q-1>h$. Testing $H^*$ on this vector, extended
by zeros on the border, gives $\|T_s^*v\|^2=b+o(1)$ uniformly.
Indeed $X^*$ differs from $M^*$ by a bounded operator. Finiteness
of the alphabet gives, eventually for all $s$,
$$
 T_sT_s^*=bI_b.
$$

Consequently $MM^*=bN I_{bN}+J_N\otimes(AA^*-bI_b)$ by the
orthogonal decomposition above. As $\|XX^*-MM^*\|_{\rm op}=O(q)$,
$$
 \mathcal U\mathcal U^*
   =J_N\otimes(bI_b-AA^*)+o_{\rm op}(N), \tag{1}
$$
where the error is in operator norm. Project on both sides away from
the constant block vectors. The left side then has rank at most $h$
and operator norm $o(N)$, so its trace gives
$\sum_x\|U_x-U_{\rm av}\|_F^2=o(N)$ for the mean $U_{\rm av}$.
Hence one value $U$ occurs at all but $o(N)$ points. For instance,
the mean squared distance between two independently sampled blocks
is $o(1)$, and any unequal pair costs at least three. Similarly
one value $V$ occurs at all but $o(N)$ points on the other side.

Compress (1) to the constants and use the adjoint analogue.
The two Gram matrices on the $h$ border indices give the second
line below. After division by $N$ the errors are $o(1)$, hence
eventually the following equalities hold exactly, since $A$ is a
bounded Eisenstein matrix and the other blocks take finitely many values.
$$
 \begin{aligned}
 AA^*+UU^*&=bI_b,\qquad A^*A+V^*V=bI_b,\\
 U^*U&=VV^*=bI_h .
 \end{aligned} \tag{2}
$$
In particular $h\le b$, $AV^*=0$ and $A^*U=0$. Also
$\|A\|_F^2=b(b-h)<b^2$. All entries of $A$ are $q+1$ modulo
$1-\omega$, so this strict inequality forces $q\equiv2\bmod3$.

## 2. Lines force a common diagonal block

At two distinct points $x,y$ in direction $s$ the row Gram block is
$$
 T_s Z_y^*+ Z_x T_s^* + U_xU_y^*-UU^*. \tag{3}
$$
This follows by expanding $XX^*$ and using (1)'s exact formula for
$MM^*$ together with (2). The last difference in (3) is bounded
and nonzero on only $o(N^2)$ pairs. The sum of squared Frobenius
norms of the first two terms together is therefore $o(N^2)$.

On one line put $K_x=T_s Z_x^*=P_x+R_x$, with Hermitian $P_x$
and skew-Hermitian $R_x$. These two spaces are orthogonal for the
real Frobenius inner product. Summing over unordered pairs on the
line, with $R_{\rm av}$ its mean skew part, gives
$$
\begin{aligned}
 \sum_{\{x,y\}}\|K_y+K_x^*\|_F^2
 &=\sum_{\{x,y\}}\big(\|P_y+P_x\|_F^2+\|R_y-R_x\|_F^2\big)\\
 &=(q-2)\sum_x\|P_x\|_F^2+
  \left\|\sum_xP_x\right\|_F^2+
  q\sum_x\|R_x-R_{\rm av}\|_F^2.
\end{aligned}
$$
This is at least $(q-2)/q$ times
$\sum_{\{x,y\}}\|K_x-K_y\|_F^2$, by the pairwise variance identity.
But $\|K_x-K_y\|_F^2=b\|F_x-F_y\|_F^2$. Every pair occurs on one
line, so $\sum_{\{x,y\}}\|F_x-F_y\|_F^2=o(N^2)$. Again one value
$F$ occurs at all but $o(N)$ points.

Call a point ordinary when all three blocks have the typical values
$F,U,V$, and let $e=o(N)$ count the remaining points. Put
$$
 Z=F-A,\qquad L_s=T_s Z^*+Z T_s^*,\qquad c=\sum_s\|L_s\|_F^2 .
$$
In each direction there are at least $(N/2-e)(q-1)$ ordinary pairs,
each with Gram block $L_s$. Therefore
$$
 Q(H)\ge (N/2-e)(q-1)c,\qquad c=o(q). \tag{4}
$$
In particular all but $o(q)$ directions satisfy $L_s=0$, by
integrality. The corresponding column block
$T_s^*Z+Z^*T_s=T_s^*L_sT_s/b$ has the same norm.

## 3. The obstruction at odd orders

If all $L_s$ vanish, then $AZ^*+ZA^*=0$ by summation and so
$$
 \|Z\|_F^2=\|F\|_F^2-\|A\|_F^2=bh.
$$
But $Z$ has all entries one modulo $1-\omega$, so $h\ge b$.
Thus $h=b$ and $A=0$. As $n=b(q^2+1)$ is odd, $q$ is even and
$b$ is odd.

Now $K_s=T_s F^*$ is skew-Hermitian with
$-K_s^2=K_s^*K_s=bFF^*$. Each $K_s$ preserves each eigenspace of
$FF^*$. On an eigenspace of positive eigenvalue $\lambda$ and
dimension $d$ its trace is $i\sqrt{b\lambda}(d-2k_s)$ for an
integer $k_s$. The traces sum to zero since $A=0$. As $q+1$ is
odd, $d$ must be even. The eigenvalues are algebraic integers, by
the characteristic polynomial over the Eisenstein integers.
Therefore $\operatorname{tr}(FF^*)/2=b^2/2$ would be a rational
algebraic integer, impossible.

Thus $c\ge1$ at odd orders. A sequence with $Q(H)=o(q^3)$ would
contradict (4), proving the general obstruction.

## 4. Removing the exceptions improves both objectives

Let $H_0$ replace all $F_x,U_x,V_x$ by $F,U,V$, keeping $D$ and the
directions. Suppose $e\ge1$. We prove
$$ Q(H)-Q(H_0)\ge c_0 eN \tag{5} $$
eventually for some $c_0>0$. We use both Gram matrices because an
exception could change just the bottom block row.

First compare the off-diagonal blocks between distinct points on
the row side. Pairs of ordinary points are unchanged. For the other
pairs, the old cost in $H_0$ was at most $e(q-1)c=o(eN)$. Fix an
exceptional point $x$ and an ordinary point $y$ in a direction with
$L_s=0$. By (3) their new block is
$$
 (F_x-F)T_s^*+(U_x-U)U^* .
$$
Write $P=F_x-F$, $R=U_x-U$. Sum the squared norm of this expression
over **all** directions. By (2) the result is
$$
 b(q+1)(\|P\|_F^2+\|R\|_F^2)+
 2\operatorname{Re}\operatorname{tr}(PA^*UR^*)
 =b(q+1)(\|P\|_F^2+\|R\|_F^2).
$$
There are $q-1$ other points in each direction. Omitting the $o(q)$
directions with $L_s\ne0$ and the $e=o(N)$ exceptional points loses
only $o(N)$ in this sum over points, uniformly in $x$. Thus each
$x$ with $(P,R)\ne(0,0)$ contributes at least $(3b-o(1))N$.
The column argument gives as much for each $x$ with a change in
$F_x$ or $V_x$. Averaging the two estimates counts every exception
at least once with weight $1/2$.

It remains to control the possible savings on the other blocks.
On the row side the diagonal point blocks of the Gram error in
$H_0$ are $FF^*+UU^*-(b+h)I_b$, and the last diagonal block is
$DD^*-hI_h$. Their total cost can decrease by only $O(e+1)$.
At each point the old block against the last $h$ rows is
$B=FV^*+UD^*$ since $AV^*=0$. The sum of the new blocks is
$$
 qA\sum_y V_y^*+\sum_x(Z_xV_x^*+U_xD^*)=NB+O_F(qe).
$$
Here $O_F$ bounds the Frobenius norm. Each block column of $M$ sums
to $qA$. Expanding around $B$ and discarding the nonnegative squared
differences shows that this cost can decrease by at most $O(qe)$.
The column estimates are identical by adjunction. This proves (5).

For the determinant put $G=HH^*/n-I$ and $G_0=H_0H_0^*/n-I$.
Both Frobenius norms are $o(1)$ by (5), and
$\|G-G_0\|_F=O(\sqrt e/q)$ because the matrices differ in $O(e)$
entries and have operator norm $O(q)$. We also have
$\|G_0\|_{\rm op}=O(1/q)$. Indeed on each $W_s$ the matrix $H_0$
acts by $qT_s+Z$, and on the constants and border it acts by
$$
 q\begin{pmatrix}A&U\\V&0\end{pmatrix}
 +\begin{pmatrix}Z&0\\0&D\end{pmatrix}.
$$
In each case the leading coefficient has Gram $bI$ by (2).

For trace-zero Hermitian $G$ of operator norm less than one write
$$
 -\log\det(I+G)=\tfrac12\|G\|_F^2+\mathcal R(G).
$$
On the segment from $G_0$ to $G$, at any matrix $W$ and in direction
$E=G-G_0$, the derivative of the remainder has modulus at most
$$
 \frac{\|E\|_F\|W\|_F\|W\|_{\rm op}}{1-\|W\|_{\rm op}} .
$$
This follows by differentiating the convergent series starting at
degree three. Here $\|W\|_F=o(1)$ and
$\|W\|_{\rm op}=O(\sqrt e/q)$ since $e\ge1$.
Thus the remainder changes by $o(e/N)$, whereas the quadratic term
increases by at least $c_0 eN/n^2$ from $H_0$ to $H$. It follows
that $|\det H|<|\det H_0|$.

This proves the asserted inverse result. In particular an optimizer
of either type must have $e=0$ whenever a construction of energy
$o(q^4)$ exists along the sequence. For the determinant statement
we used the equivalence between this energy condition and a
normalized determinant tending to one, proved at the beginning of
[the core edit note](core-edits.md).

## 5. Optimizing three rows per point

Now take $b=h=3$, $q=2^{2r+1}$, $\omega=e^{2\pi i/3}$ and
$\delta=\omega-\omega^2$. Any optimizer satisfies
$Q=O(q^3)$ by comparison with the construction. For a determinant
optimizer this follows by expanding the logarithm as in §4, giving
$-\log(|\det H|^2/n^n)=(1+o(1))Q/n^2$ once $Q=o(q^4)$.
We therefore have the uniform form of §4, $A=0$ by (2), and
$c=O(1)$ by (4).

Some $T=T_s$ has $TF^*$ skew-Hermitian since only boundedly many
directions have $L_s\ne0$. We first show that this forces $\operatorname{rank} F=1$.

Joint row and column permutations and ternary phase multiplications
on $T,F$ preserve skew-Hermiticity and the Frobenius norm in question.
Dephasing $T$ and permuting its last two rows reduces it to the
Fourier matrix $W=(\omega^{ij})_{0\le i,j<3}$, since every row
orthogonal to the all-ones row contains all three symbols.

Each column of $K=WF^*$ is $Wu$ for a ternary triple $u$. A constant
triple or a triple of three distinct symbols produces a single nonzero
entry in $3\mu_3$, with $\mu_3=\{1,\omega,\omega^2\}$. This cannot
occur in a skew-Hermitian $K$ since such an entry is neither purely
imaginary nor paired with its negative conjugate. Indeed, every other
type of column has all entries of modulus $\sqrt3$.

To see the latter case explicitly, write $u$ with two entries equal
to $a$ and one equal to $a\omega^h$ at position $k$, with
$h\in\{-1,1\}$. Then

$$
Wu=-h\delta a\,
(\omega^h,\omega^{-h+k},\omega^{-h-k})^{\mathsf T}.
$$

The sign $-h$ must be the same for all columns by skew-Hermiticity
and the disjointness of $\mu_3$ and $-\mu_3$. Thus $L=K/(-h\delta)$
is Hermitian, has entries in $\mu_3$, and has diagonal $1$. Its
three column products are equal to $\omega^{-h}$. Write
$\alpha=L_{01}$, $\beta=L_{12}$, $\gamma=L_{20}$. Equality of the first two
products gives $\bar\alpha\gamma=\alpha\bar\beta$, hence $\alpha\beta\gamma=1$. This makes
$L$ rank one, proving the assertion about $F$.

A rank-one ternary $F$ can be made $J=J_3$ by phase multiplications,
applied simultaneously to every direction matrix. For a direction
$T$, let $v=T\mathbf 1$. Then

$$
\|TJ+JT^*\|_F^2=54+2\operatorname{Re}\big((\mathbf 1^{\mathsf T}v)^2\big).
$$

The Fourier calculation above, allowing ternary row phases and
permutations, shows that $v$ has one entry in $3\mu_3$ and two zeros,
or has all three entries in a common set $\pm\delta\mu_3$ with a
single choice of sign. In the first case the squared norm is $45$
or $72$. In the second case three distinct entries give $54$, exactly
two equal entries give $45$ or $72$, and three equal entries give
$0$ or $81$. Thus each nonzero direction contributes at least $45$.
There must be at least two such directions since $\sum_s L_s=0$
and $c>0$ by §3. This gives $c\ge90$.

For either optimum, $c=90$ eventually. Indeed both comparisons with
the main construction give $\limsup Q/q^3\le45$. Use (4) and
integrality. Therefore exactly two directions have cost 45.
For each of the two, $z=\mathbf1^*T_s\mathbf1$ has modulus three
and real part $\pm3/2$ by the preceding calculation. The signs are
opposite since $\sum_s z_s=0$, writing $z_s$ for the value in each
direction. In every other direction $z_s=\pm3\delta$.
It follows from §3 of the main note that the absolute determinant
on all nonconstant summands is exactly the one in that construction.

It remains to choose the corner. Put $B=JV^*+UD^*$. In the uniform
form the energy is exactly
$$
 45N(q-1)+27N+N\|B\|_F^2+\tfrac12\|DD^*-3I_3\|_F^2 .
$$
If $B\ne0$, its contribution alone eventually exceeds the last
27 units of the reference energy. If $B=0$, then
$D^*=-U^*JV^*/3$ has rank one and $DD^*$ has eigenvalues $9,0,0$,
giving precisely those 27 units.

For the determinant the remaining six-dimensional summand has Gram
$$
 \begin{pmatrix}
 3q^2I_3+3J&qB\\ qB^*&3q^2I_3+DD^*
 \end{pmatrix}.
$$
Its trace is $6n$. When $B=0$ its determinant is the one in the
main note. When $B\ne0$, after division of the Gram by $n$ the
negative log determinant is of order $q^{-2}$ by the trace-zero
expansion of §4, since the squared Frobenius deviation is of this
order. For $B=0$ the loss is only $O(q^{-4})$. All comparisons are
uniform because the blocks have fixed size and a finite alphabet.
This proves both optimality assertions.
