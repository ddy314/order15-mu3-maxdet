# Barba equality for every even prime power

**Theorem.** Let $q=2^e$, $e\ge1$, and put $v=q^2+(q+1)^2$.
There is a symmetric design with parameters

$$
(v,k,\lambda)=\left(2q^2+2q+1,\ q^2,\ \frac{q(q-1)}2\right).
$$

Consequently the maximal determinant of a real sign matrix of
order $v$ is

$$
\boxed{D_v=(2q+1)(v-1)^{(v-1)/2}.}
$$

In particular **$D_{145}=17\cdot12^{144}$**. At this order we
construct all 145 blocks of size 64 with intersection 28.
Together with the odd prime power result of Brouwer and Whiteman
recalled in [Egan et al., Problem 5](https://arxiv.org/pdf/2610.27175v3#page=11),
this gives equality for every prime power $q$. The question for
arbitrary integers $q$ includes $q=6$, giving order 85.

The key is to label affine lines by points so that **the square
of the incidence matrix counts intersections with conics**.
Tangency then gives the exact parity needed to divide a matrix
by two. All the matrices used below are given by formulas.

## 1. An incidence matrix whose square detects tangency

Work in $\mathbb F_q^2$ with the origin removed. Partition the
$q^2-1$ points into the $q+1$ directions, each of size $n=q-1$.
Write $K$ for the matrix with ones within these groups and zeros
elsewhere. Let $J$ always denote an all-ones matrix of the
indicated size.

Take a quadratic form $Q$ vanishing only at the origin, with
polar form $B$.
For instance set

$$
Q(a,b)=a^2+ab+\delta b^2,\qquad
B((a,b),(c,d))=ad+bc,
$$

where $\delta$ is outside the image of $s\mapsto s^2+s$.
Such a choice exists since this additive map has kernel of size
two. Define a binary matrix $C$ by

$$
C_{xy}=[\,B(x,y)=Q(y)\,].
$$

Each diagonal group block vanishes, and every other block is
a permutation matrix. Indeed on a direction different from that
of $x$, the equation at $y=tu$, $t\ne0$, reduces to
$t=B(x,u)/Q(u)$. In a column the equation is linear in $x$.

Distinct columns in one direction represent distinct parallel
affine lines. Columns in different directions meet in one
nonzero point. Thus

$$
C^TC=CC^T=qI+J-K. \tag{1}
$$

For the second equality observe that $C$ and $C^T$ preserve
the group constants and their perpendicular. On the constants
both act by $J_{q+1}-I_{q+1}$, and on the perpendicular $C^TC=qI$.

**Tangency lemma.** If $C_{xy}=1$ then $(C^2)_{xy}=1$.
Otherwise $(C^2)_{xy}$ is zero or two. In particular
$C^2\equiv C\bmod2$.

**Proof.** An intermediate point $z$ lies on the affine line
$B(z,y)=Q(y)$ and satisfies $Q(z)=B(x,z)$. The latter equation
is $Q(z+x)=Q(x)$. Write the line as $z=z_0+ty$. It avoids
the origin. The equation in $t$ is

$$
Q(y)t^2+\big(Q(y)+B(x,y)\big)t+Q(z_0)+B(x,z_0)=0.
$$

Its leading coefficient is nonzero. The linear term vanishes
exactly when $C_{xy}=1$, and in that case squaring is bijective
in the field. Otherwise the quadratic is separable, so any root
in the field has a distinct partner there. $\square$

## 2. The two halves of the interior

Put

$$
t=q/2,\qquad c=t-1,\qquad m=2(q+1),\qquad
d=q(q+1)/2,\qquad \lambda_2=2t(t-1).
$$

We use $q\ge4$ here. For $q=2$ the points and lines of the
projective plane over $\mathbb F_3$ already give $(13,4,1)$.

In each direction put a binary square of order $n$ with line
sums $c$ and Gram $(q/4)I+(q/4-1)J$. Take, for example, rows
and columns indexed by the nonzero vectors of $\mathbb F_2^e$,
with a one for zero dot product. A nonzero vector annihilates
$q/2-1$ nonzero vectors and two distinct ones annihilate
$q/4-1$ together. Let $D$ be the direct sum of these squares,
in any orderings inside the groups.

Make the following matrix of order $mn=2(q^2-1)$, writing $L=C^T$.

$$
\boxed{\displaystyle
R=\begin{pmatrix}
 K+D(C-I)&D(C+I)\\[2mm]
 J-(L^2+L)/2&(L^2-L)/2
\end{pmatrix}.} \tag{2}
$$

The first block row is binary because $C$ has permutation
blocks off the diagonal and zero diagonal blocks. On the diagonal
the two blocks use the complement of $D$ within its groups
and $D$ itself. The second block row is binary by the tangency
lemma applied after transposition.

We claim that for $H$ the $mn\times m$ group indicator matrix,

$$
RH=R^TH=H(I_m+cJ_m),\qquad
RR^T=dI-(t+1)HH^T+\lambda_2J. \tag{3}
$$

**Group constants.** In the small block tables $C,L$ act by
$J_{q+1}-I$ and $L^2$ by $(q-1)J_{q+1}+I$. Also $D$ acts by
$cI$ and $K$ by $nI$. Thus the four tables in (2) are
$I+cJ,cJ,cJ,I+cJ$ in reading order, for both row and column
counts. This proves the first part. The table Gram is
$I_m+n\lambda_2 J_m$, since $2c+mc^2=n\lambda_2$.

**Group contrasts.** On vectors summing to zero in each group,
$K,J$ vanish, $CC^T=C^TC=qI$ and $DD^T=(q/4)I$.
The first diagonal block of $RR^T$ is then
$2D(CC^T+I)D^T=dI$. The second is
$(L^2C^2+LC)/2=dI$. The cross block vanishes because

$$
-(C-I)(C^2+C)+(C+I)(C^2-C)=0.
$$

This is what selects the quadratic polynomials in (2).
The two possible group counts in each row come from inserting
the block constants. Since $d-(t+1)n=1$, the two spaces give
exactly the second identity of (3). No commutation between $C$
and $D$ is required.

## 3. Attaching the border

Here is the construction direction of the
[group-divisible design theorem](divisible.md), included to make
the proof self-contained. Take a real Hadamard matrix of order
$m+2=2q+4$, supplied in Section 4. Normalize the first row and
column to all ones, delete them and replace $-1$ by zero.
The resulting binary square of order $h=m+1$ has line sums
$2t+1$ and both Gram matrices $(t+1)I+tJ$ by orthogonality.

Put a selected row in the form $x=(0_{2t+2},1_{2t+1})$ by a
column permutation, then delete it to obtain $V$. Form $W$ by
complementing the first $2t+2$ columns of $V$. Each row of $V$
has $t+1$ ones in the first part and $t$ in the second. Thus
$WW^T=VV^T=(t+1)I+tJ$. Put

$$
U=\operatorname{diag}(I_{2t+2},J_{2t+1}-I_{2t+1}),\qquad
A=\begin{pmatrix}
U&V^TH^T\\ HW&R
\end{pmatrix}. \tag{4}
$$

This is binary of order $h+mn=v$. In the upper diagonal block
of $AA^T$ we have

$$
UU^T+nV^TV
 =I+n x^Tx+n\big((t+1)I+tJ-x^Tx\big)=dI+\lambda J.
$$

In the lower one, adding $HWW^TH^T$ to (3) gives the same
formula since $t+\lambda_2=\lambda$. For the cross block it
suffices by (3) to check

$$
UW^T+V^T(I+cJ)=\lambda J .
$$

The entries in the first part are $1+c(2t+1)$ and those in
the second part are $t+2tc$, both equal to $\lambda$.

It follows that $AA^T=dI+\lambda J$. Each row has weight
$d+\lambda=k$. Invertibility and $d+v\lambda=k^2$ then give
the same column weights and column Gram. This proves the
design assertion.

## 4. The required Hadamard orders

For completeness set $r=q/4$, a power of two. Take sign
polynomials $P,Q$ of length $r$ with

$$
|P(z)|^2+|Q(z)|^2=2r\qquad (|z|=1).
$$

Start with $1,1$. To double a length $s$ replace the pair by
$P+z^s Q,P-z^s Q$. These are sign polynomials on consecutive
degrees starting at zero and the displayed identity doubles.

Set $l=2r+1$. Use the four polynomials

$$
P(z)+\epsilon z^r Q(z)+\eta z^{2r},
\qquad \epsilon,\eta\in\{1,-1\}.
$$

Their squared moduli sum to $4l$ on the unit circle. The four
circulants $A_0,B_0,C_0,D_0$ of order $l$ with these coefficient
rows therefore have row Grams summing to $4l I$, by evaluation
at the $l$th roots of unity.

Use the Goethals–Seidel array. With $P_0$ the permutation
$i\mapsto-i$ modulo $l$, it is

$$
\begin{pmatrix}
 A_0&B_0P_0&C_0P_0&D_0P_0\\
 -B_0P_0&A_0&-D_0^TP_0&C_0^TP_0\\
 -C_0P_0&D_0^TP_0&A_0&-B_0^TP_0\\
 -D_0P_0&-C_0^TP_0&B_0^TP_0&A_0
\end{pmatrix}.
$$

Its row Gram is $4l I$ by commutation of circulants and
$P_0 M P_0=M^T$ for each circulant $M$. This supplies the
order $4l=2q+4$ without any extra existence hypothesis.

## 5. The determinant and optimality

Let $X=J-2A$. The parameters give $XX^T=4dI+J=(v-1)I+J$,
so $|\det X|=(2q+1)(v-1)^{(v-1)/2}$.

Here is a short verification of the Barba upper bound. For
any nonsingular sign matrix of odd order $v>1$ let $a_i$ be
its positive Gram eigenvalues, $s=v-1$ and $b=2v-1$. Then

$$
\sum_i (a_i-s)=v,\qquad \sum_i (a_i-s)^2\ge v^2.
$$

Indeed the Gram minus $sI$ has diagonal one and all off-diagonal
entries odd. If some $a_i\ge b$, the arithmetic-geometric mean
inequality on the other eigenvalues gives product at most
$b s^{v-1}$, since $x((v^2-x)/(v-1))^{v-1}$ decreases for
$x\ge v$ in its range.

Otherwise, for $0<x\le b$ we have

$$
\log x\le\log s+\frac{x-s}{s}-c_0(x-s)^2,\qquad
c_0=\int_0^1\frac{u}{s(s+u(b-s))}\,du>0.
$$

To see this, replacing $b$ by $x$ in the integral gives
equality by integration. The integral decreases with $x$.
Summing the inequality and using the two moments gives the
same upper bound for the log product as for the eigenvalues
$b,s,\ldots,s$, where all inequalities are equalities.
This proves optimality.

## 6. Specialization at 145

Take $\mathbb F_8=\mathbb F_2[w]/(w^3+w+1)$ and $\delta=1$.
There is no root of $s^2+s+1$ in this field since its
multiplicative group has order seven. Use the nine directions
through $(1,a)$ for $a\in\mathbb F_8$ and $(0,1)$, with the
seven nonzero scalar multiples in each. For $D$ use their
three-bit scalar coordinates in the basis $1,w,w^2$ on both
sides of the dot product.

The matrix $C$ has order 63, and (2) has order 126 with 18
groups of size seven. Its rows have size 55 and intersections
19 inside each group and 24 between groups. The four length-five
rows in Section 4 are $(1,1,\epsilon,-\epsilon,\eta)$.
They give the border from order 20. Equation (4) now has 145
rows and Gram $36I+28J$. This instance and the general proof
require no enumeration.

The orderings inside the directions and the assignment of the
border rows can vary independently. The [recognition theorem](recognition.md)
recovers these data up to isomorphism, allowing an [exact count
for a family at 145](count.md).
