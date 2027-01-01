# Unweighted approximation and square trades

In the range relevant to short distances the arithmetic approximation
of [the projection theorem](projection-density.md) can be carried out
with **all weights equal to one**.

**Theorem.** Suppose $m\ge27$ and $1/3\le\alpha=r/m<1/2$.
Hermitian projections of order $m$ and constant diagonal $\alpha$
with entries in $K=\mathbb Q(\omega)$ are dense among all complex
Hermitian projections of that order and diagonal.

The same conclusion holds for every [short-distance candidate](spectrum.md)
$d=m/j$, $\lambda=(d^2+3)/4$, $r=(m-j)/2$.
Indeed $1<4m/(d^2+3)<4/3$ implies $3j^2-2<m<4j^2$ and
$d^2>3m-3$. For $m\ge27$ this ensures the displayed range of
$\alpha$. For $m<27$ the parity rule $m\equiv j\bmod2$ and
the strict inequalities leave only $(m,j)=(12,2),(14,2)$,
treated by the same construction below.
Consequently any strict real
solution of the triangle inequalities yields exactly the required
normalized distance using **equal squares**. Indeed choose an
arithmetic approximation $P$ retaining the strict inequalities and
put
$$
 C=I/2+d(P-I/2),\qquad B=I+\bar\omega C.
$$
Then $C_{ii}=0$, $C^2-C=(\lambda-1)I$, and the two matrices
$B,B+(\omega-1)I$ have entries in the triangle over $K$ and Gram
$\lambda I$. Apply the [lifting theorem](lifting-lemma.md) to $B$ and
change the diagonal blocks. They are disjoint in rows and
columns, and each is a square of the same size.

This also settles the case where every boundary entry of $C$ is
a side midpoint. In fact diagonal conjugation by sufficiently small,
pairwise distinct phases takes each such off-diagonal entry to a
non-midpoint on the circle of radius $1/2$, strictly inside the
triangle. All initially strict inequalities persist. In particular
this applies to the [construction for large parameters](large-spectrum.md),
by the strict bounds in Section 6 and the direction argument of
[the projection theorem](projection-density.md). Its only boundary entries in the unweighted, Hermitian
normalization are within groups and equal $-1/2$.

The existence test for a strict solution is effective by real
quantifier elimination. Once it succeeds, enumerate finite words of
the rational Cayley rotations from the starting point below,
including component joining, and test the inequalities exactly in
$K$. Density guarantees termination for a positive strict test.

## The arithmetic starting point

In the orbit proof of the projection theorem, all pair rotations
and component-joining rotations admit approximations preserving
one fixed weight matrix. Thus it suffices to construct one projection
with entries in $K$ and the specified constant diagonal.

Partition the coordinates into one packet of size $h$ and packets
of size four. Use the following choices, with unnormalized orthogonal
bases all of whose entries have modulus one and belong to $K$.

| $m\bmod4$ | $h$ | basis |
|---|---:|---|
| 0 | 16 | Sylvester matrix of order 16 |
| 1 | 9 | two ternary Fourier factors |
| 2 | 18 | a ternary Fourier factor and the order-six ternary matrix below |
| 3 | 27 | three ternary Fourier factors |

The small packets use the Sylvester matrix of order four.
For the order-six factor take the powers of $\omega$ with exponents
$$
 \begin{pmatrix}
 0&0&0&0&0&0\\
 0&0&1&1&2&2\\
 0&1&0&2&2&1\\
 0&1&2&0&1&2\\
 0&2&2&1&0&1\\
 0&2&1&2&1&0
 \end{pmatrix}.
$$
The difference of any two rows has each residue twice.

Let $r_0\in\{0,1,2,3\}$ satisfy $r_0\equiv r\bmod4$. Choose the
largest integer $r_*\le\alpha h$ congruent to $r_0$ modulo four.
It exists with $0\le r_*\le h-4$, since $\alpha h\ge3$ and
$\alpha h<h/2\le h-4$. For $(12,2)$ take the Sylvester matrix of
size $h=8$ and $r_*=1$, and for $(14,2)$ use the order-six matrix
with $h=6$ and $r_*=2$. In the large packet project onto the first
$r_*$ basis directions and reserve the next four as active axes.
Assign zero to all remaining directions. Use all four axes in every
small packet.

On the active axes we want a projection $Q$ with diagonal blocks
$b_i I_4$, where $h_i$ denotes the size of packet $i$ and
$$
 b_i=(\alpha h-r_*)/4\quad\text{in the large packet},\qquad
 b_i=\alpha\quad\text{in the small packets}.
$$
All $b_i$ lie in $[0,1]$, and their sum is the integer $(r-r_*)/4$.
Require in addition
$$
 \frac{Q_{ik}}{\sqrt{h_i h_k}}\in\mathbb Q^{4\times4}
       \quad\text{for all blocks}.
 \tag{1}
$$
Indeed the normalized bases divide their columns by $\sqrt{h_i}$.
Thus (1) ensures that the resulting projection has entries in $K$.
A coordinate in packet $i$ receives $4b_i/h_i$ on its diagonal,
plus $r_*/h$ in the large packet. These give exactly $\alpha$.

## Four-dimensional splitting with specified normalizations

Merge two nonintegral $a,b$ in the list $(b_i)$ into $c=a+b-e,e$
where $e=0$ for $a+b\le1$ and $e=1$ otherwise. Repeat until all
entries are integral. Start with their scalar diagonal blocks as a
projection and reverse the operations. A block with integral diagonal
$eI_4$ has no cross terms. To reverse a merge let $h_c$ be the old
size parameter on the carried block, and $h_1,h_2$ the target size
parameters. Put
$$
 z_1=(a-e)/(c-e),\quad z_2=1-z_1.
$$
For $i=1,2$ choose a rational $4$ by $4$ matrix $U_i$ with
$U_i^T U_i=(z_i h_c/h_i)I_4$ by the four-square theorem and
quaternion multiplication. Explicitly the quaternion matrix for a
sum $f^2+g^2+u^2+v^2$ is
$$
 \begin{pmatrix}
 f&-g&-u&-v\\ g&f&-v&u\\u&v&f&-g\\v&-u&g&f
 \end{pmatrix}.
$$
Every positive rational is a sum of four rational squares by clearing
a square denominator. Set $D_i=\sqrt{h_i/h_c}\,U_i$. The stacked
matrix $V=(D_1^T,D_2^T)^T$ is an isometry. Insert the carried
four-dimensional space by $V$ and give its orthogonal complement
in the eight axes value $e$. The new principal block is
$eI_8+(c-e)VV^T$, with the required diagonal blocks. Its cross block
divided by $\sqrt{h_1h_2}$ is $(c-e)U_1U_2^T/h_c$. Cross terms to
any outside packet $k$ become $D_i Q_{ck}$, and
$$
 \frac{D_i Q_{ck}}{\sqrt{h_i h_k}}
     =U_i\frac{Q_{ck}}{\sqrt{h_c h_k}}.
$$
Hence (1) holds at each reversal and the construction is complete.
