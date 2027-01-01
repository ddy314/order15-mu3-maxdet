# One ternary matrix with a large determinant and almost equal singular values

**Theorem.** For every fixed $c>0$ and all sufficiently large $n$ there is an $n$-square
matrix $H$ over $\mu_3$ satisfying both
$$
 \max_i |s_i(H)/\sqrt n-1|
     \le \exp\left(-c\frac{\log n}{\log\log n}\right),\qquad
 -\log\frac{|\det H|}{n^{n/2}}
     \le \exp\left(O_c\left(\frac{\log n}{\log\log n}\right)\right)
 \tag{1}
$$
where the implicit constant depends on $c$. The $s_i$ are the singular values.

The construction starts at a nearby larger ternary Hadamard order.
Deleting rows and columns can damage a few singular values badly.
We repair them by shifting along chains of orthonormal directions.
At each intermediate step the old map on a direction is an actual
rectangle of the Hadamard matrix. The new map occupies a larger
rectangle, with much smaller entries. This lets us round to third
roots while changing only a small part of the matrix.

The auxiliary unitary used to organize the chains is close in
operator norm to the Hadamard matrix after normalization. We use
that comparison only in the singular-value argument. For the
determinant estimate we count changed entries relative to the
original Hadamard matrix.

## 1. A variable order with one dominant interval

Let $\omega=\exp(2\pi i/3)$ and $\mu_3=\{1,\omega,\omega^2\}$.
We use the local matrices $S,Z,D,E$ of
[the enlargement construction](inflation.md), with $S$ of order
108. A hat on a Hadamard matrix denotes division by the square
root of its order. Fix $A>2c$ and put
$$
 B_0=\exp\left(A\frac{\log n}{\log\log n}\right).
$$
Choose $k=O(\log n/\log\log n)$ so that every integer
$0\le m'\le n$ is a sum of $t$ terms $3^i6^j$ with
$9t+2\le k$. This is possible by Section 6 of that construction,
using the empty sum for zero. The same bound holds for
$\log(108^k)$.

Put $\sigma_0=9\cdot108^k$. Choose $a$ maximal such that
$$
 L=3^a,\qquad r_0=\frac{n}{\sigma_0(L+1)}\ge B_0 .
$$
Then $B_0\le r_0<3B_0$. Choose an integer $r\le r_0$ supporting
a ternary Hadamard matrix $H_r$ with $r_0-r\le B_0^{o(1)}$,
using the gap estimate in the enlargement proof. We use $r$
only as an external tensor factor, allowing us to tune the
fraction occupied by the interval. Set
$$
 \sigma=r\sigma_0,\qquad M=L+1+18m',\qquad N=\sigma M
$$
with the smallest $m'\ge0$ such that $N>n$. Then $m'\le n$ and
$$
 1\le d=N-n\le18\sigma,\qquad
 1-L/M=O(B_0^{-1+o(1)}). \tag{2}
$$
Indeed $\sigma(L+1)=nr/r_0\le n$ and $1-r/r_0\le B_0^{-1+o(1)}$,
whereas $L=n^{1-o(1)}$. Fix a constant $C$ depending on $A$ large enough that
$B=B_0^C\ge18\sigma$ throughout.

## 2. A ternary Hadamard matrix adapted to that interval

### A three-dimensional delay product

Take $H_3=(\omega^{xy})_{x,y\in\mathbb F_3}$,
$A_3=\operatorname{diag}(\omega^{x^2})H_3$ and
$B_3=\operatorname{diag}(\omega^{-x^2})H_3$.
For $\delta=\omega-\omega^2$, completing the square gives
$B_3^*H_3$ in $\delta\mu_3$ entrywise and
$A_3^*H_3$ in $-\delta\mu_3$. Put $\Delta(z)=\operatorname{diag}(1,z,z^2)$
and define
$$
 P(z)=\delta^{-1} A_3
 \Delta(z^{3^{a-1}}) H_3
 \Delta(z^{3^{a-2}}) H_3\cdots
 H_3\Delta(z) B_3^*
 =\sum_{l=0}^{L-1}P_l z^l .
$$
There are $a$ delays and $a-1$ copies of $H_3$ between them.
Then
$$
 P(z)P(z)^*=LI_3\quad(|z|=1),\qquad
 P_lH_3,\ P_l^*H_3\ \text{ternary}. \tag{3}
$$
The norm identity follows from unitarity after normalization.
The ternary digits of $l$ specify every delay index. Hence $P_l$
is $\delta^{-1}$ times a third root times the outer product
of an $A_3$ column with a $B_3$ column. For the adjoint use
$\bar\delta=-\delta$, giving the other assertion in (3).

### A matrix variable in the enlargement construction

On $G=\mathbb Z_M\times\mathbb Z_3$ use the interval
$$
 I=\{a_0,\ldots,a_0+L-1\},\qquad a_0=-(L-1)/2
$$
in the cyclic coordinate. Then $-I=I$. Define a matrix-valued
function $Q$ supported on $I\times\mathbb Z_3$ by
$Q(a_0+l,c)=\omega^{c^2}P_l$.
Use the Fourier convention $\mathcal F Q(\chi)=
\sum_s Q(s)\overline{\chi(s)}$. By (3) and the order-three
quadratic sum,
$$
 (\mathcal F Q)(\chi)(\mathcal F Q)(\chi)^*=3L I_3. \tag{4}
$$

The remaining cyclic positions form an interval of length
$18m'+1$ centered at $M/2$. Translation by $M/2$ commutes
with negation. Relative to this center, use the positive
$9m'$ positions and their negatives as in Section 5 of
[the enlargement proof](inflation.md), with nine intervals
per summand $3^i6^j$ of $m'$, each paired with its negative
and using the distinct second-coordinate frequencies there.
Use one further scalar function equal to $\omega^{c^2}$ on the
central fiber and zero elsewhere. We obtain $9t+1$ scalar
functions $p_i$, indexed starting at $2$, whose supports partition the complement and
are each closed under negation. At every character
$$
 \sum_i |(\mathcal F p_i)(\chi)|^2=54m'+3=3(M-L). \tag{5}
$$
Indeed for each paired function only one of its intervals can
contribute at any frequency in $\mathbb Z_3$, so its interval
start affects only the phase.

Use $k$ tensor positions of order 108 with $Q$ at position
one, the scalar functions at subsequent positions and any
unused positions padded by zero functions. Include one
additional label of dimension three for the matrix variable.
At each frequency use as first summand
$$
 \big(E\otimes I_{108^{k-1}}\otimes \mathcal F Q
 +(I-E)\otimes I_{108^{k-1}}\otimes(\mathcal F Q)^*\big)
 (D\otimes I_{108^{k-1}}\otimes I_3). \tag{6}
$$
Each later summand is the standard scalar summand at its assigned
position $i$, explicitly
$$
 Z^{\otimes(i-1)}\otimes D(\mathcal F p_i)
   \otimes I_{108^{k-i}}\otimes I_3 .
$$
By (4), (6) is skew-Hermitian and squares to $-3LI$, since
$D$ interchanges the two halves. It anticommutes with all
later summands because these have $Z$ in their first position
and $Z$ commutes with $E$ and anticommutes with $D$.
The later summands still anticommute in pairs and their sum
squares to $-3(M-L)I$ by (5).

Take the convolution on $G$ with this Fourier multiplier,
right multiply at each site by
$\widehat S^{\otimes k}\otimes\widehat H_3$, divide by
$\sqrt{3M}$ and tensor with $\widehat H_r$. Write the resulting
unitary of order $N$ as
$$
 U=\lambda U_0+\sqrt{1-\lambda^2}\,U_1,\qquad
 \lambda=\sqrt{L/M},\qquad N_0=\sigma L,
 \tag{7}
$$
where $U_0,U_1$ are the unitaries from the first and remaining
parts normalized separately. By (2),
$\|U-U_0\|_{\rm op}=O(B_0^{-1/2+o(1)})$.

The matrix $\sqrt N U$ is ternary. Indeed the first summand
has time coefficients using $Q(s)$ or $Q(-s)^*$ according to
the output half. On its support the three-dimensional factors
after multiplication are ternary up to normalization by (3).
The first factor uses $DS$, also ternary. Later summands use
the scalar construction and the extra factor $H_3$.
The supports are disjoint. Thus $U$ coincides with $\lambda U_0$
on the support of $U_0$, whose nonzeros have modulus
$1/\sqrt{N_0}$.

## 3. Exact rectangles at nested scales

For each $s=3^h$, $1\le h<a$, there are unit vectors $u,v$
flat on their respective supports $\mathcal A,\mathcal B$ with
$$
 U_0v=u,\qquad
 U_0|_{\mathcal A\times\mathcal B}=(uv^*)|_{\mathcal A\times\mathcal B},
 \qquad |\mathcal A|=3L/s,\qquad|\mathcal B|=\sigma s/3. \tag{8}
$$
In the cyclic coordinate the row support lies on a progression
of step $s$ with $L/s$ terms. The column support lies over an
interval of length at most $s$. We can translate both cyclic
supports by any common amount.

To see this, fix one output label of the $108^k$ coordinates
in the $E$ half, one output in $\mathbb Z_3$ and one output
of the last tensor factor of size $r$. On these outputs $U_0$
acts as a product of

* a fixed unit row $w^*$ flat on $3r108^k=\sigma/3$ entries,
  from $D\widehat S,\widehat S,\widehat H_r$ and the normalized
  order-three chirp convolution,
* the cyclic convolution with symbol
  $z^{a_0}V(z)$, where $V(z)=P(z)\widehat H_3/\sqrt L$.

Here $z$ is the character variable for the cyclic coordinate,
so $z^l$ means a shift by $l$. The second factor acts on the
remaining three labels. Its normalized product has the form
$$
 V(z)=(\sqrt3/\delta)\widehat A_3
 \Delta(z^{3^{a-1}})\widehat H_3\cdots
 \widehat H_3\Delta(z)(\widehat B_3^*\widehat H_3).
$$
All constant matrices are unitary and flat, including the last
product by the quadratic sum. Cut immediately to the left of
the delay $\Delta(z^{3^{h-1}})$, giving
$$
 V(z)=X(z^s)Y(z),\qquad
 X(w)=\sum_{i=0}^{L/s-1}X_i w^i,\qquad
 Y(z)=\sum_{j=0}^{s-1}Y_j z^j .
$$
The two factors are unitary on the circle. Fix the intermediate
coordinate indexed by $0$. The row $e_0^*Y_j$ is nonzero exactly
for $0\le j<s/3$ because the leftmost delay of $Y$ fixes its
output coordinate at the highest ternary digit of $j$.
On that interval all other rows of $Y_j$ vanish. Thus
$$
 X_iY_j=X_i e_0 e_0^*Y_j\qquad (0\le j<s/3). \tag{9}
$$
For these $j$ all entries of $e_0^*Y_j$ have modulus $1/\sqrt s$.
Likewise for every $i$ all entries of $X_i e_0$ have modulus
$1/\sqrt{3L/s}$. In each case prescribing the coefficient index
fixes every delay index, leaving a single product of flat
entries. There are $h$ flat factors in $Y$ and $a-h+1$ in $X$.

Put $u$ on cyclic positions $a_0+si$ with label vectors $X_i e_0$
and the fixed output labels above. Put $v$ on positions $-j$
with label vectors $Y_j^*e_0$ and the fixed input vector $w$.
Both have norm one. Multiplication by $Y$ sends the cyclic
vector with coefficients $Y_j^*e_0$ at $-j$ to $e_0$ at zero.
Thus $U_0v=u$ on the selected output labels and, since $U_0$ is
unitary, all other outputs vanish. On the support rectangle the
difference of the cyclic indices is $a_0+si+j$ modulo $M$,
with $0\le si+j<L$. Equation (9) gives the claimed equality of
entries. The support sizes follow directly, and translation
invariance proves the last assertion.

## 4. Arranging the chains

Put $J=\lfloor\log L/(20\log B)\rfloor$ and $q=L^{1/J}$,
so $J\to\infty$, $J=O(\log\log n)$ and $B^{20}\le q\le B^{40}$
eventually. Let $s_j$ be the largest power of three at most
$L^{1-j/J}$ for $0\le j\le J$. Thus $s_0=L$, $s_J=1$ and
$$
 q/3\le s_j/s_{j+1}\le3q,\qquad s_{j+1}\mid s_j.
 \tag{10}
$$

Select any $d$ distinct output coordinates to delete and any
$d$ distinct input coordinates to delete. Denote the corresponding
coordinate projections by $P_R,P_C$ and list the coordinates
as $r_i,c_i$ for $1\le i\le d$. Use the endpoint directions
$$
 u_{i,0}=e_{r_i},\quad v_{i,0}=U_0^*e_{r_i},
 \qquad
 v_{i,J}=e_{c_i},\quad u_{i,J}=U_0 e_{c_i}.
$$
At each interior step $0<j<J$ of each chain choose
$u_{i,j},v_{i,j}$ from (8) at scale $s_j$. Denote all supports
by $\mathcal A_{i,j},\mathcal B_{i,j}$.

All interior row supports can be taken pairwise disjoint and
avoiding the deleted rows, with all interior column supports
simultaneously pairwise disjoint and avoiding the deleted columns.
Indeed choose the common translations successively. Two cyclic
intervals of lengths $s,s'$ forbid at most $s+s'$ translations.
Two progressions of steps $s,s'$ forbid at most
$1+2L/\min(s,s')$ translations since their differences, up to
a fixed translation and before reduction modulo $M$, lie in
$[-L,L]$ and are multiples of the smaller step. Here we used
divisibility in (10). Avoiding a single deleted coordinate costs
at most the respective interval or progression length. All these
bounds are $O(M/B^{20})$ by (10) for interior indices, and the
number of restrictions per choice is $O(dJ)\le O(B^2)$.

Let $\mathcal U,\mathcal V$ be the matrices of all these columns
$u_{i,j},v_{i,j}$ including the endpoints. We have
$\mathcal U=U_0\mathcal V$ and
$$
 \|\mathcal V^*\mathcal V-I\|_{\rm op}
 =\|\mathcal U^*\mathcal U-I\|_{\rm op}
 \le d/\sqrt{N_0}=o(1). \tag{11}
$$
Indeed all inner products between different columns vanish except
possibly between the two endpoint groups. Those are entries of
$U_0$ or their conjugates, so the rectangular cross block has
the indicated bound even in Frobenius norm.

## 5. Shifting the directions

On the chain index space let $J_0$ send $(i,j)$ to $(i,j+1)$
for $j<J$ and annihilate the last coordinate of each chain.
Consider
$$
 T=U_0+\mathcal U(J_0-I)\mathcal V^* .
$$
Put $\epsilon_0=d/\sqrt{N_0}$. Equation (11) gives
$$
 \begin{aligned}
 T^*T
 &=I+\mathcal V(J_0^*J_0-I)\mathcal V^*
      +O_{\rm op}(\epsilon_0)
 =I-P_C+O_{\rm op}(\epsilon_0),\\
 TT^*&=I-P_R+O_{\rm op}(\epsilon_0).
 \end{aligned}
$$
For example the first error term is
$\mathcal V(J_0-I)^*(\mathcal U^*\mathcal U-I)(J_0-I)\mathcal V^*$.
Write $[X]$ for the $n$-square submatrix retaining the undeleted
rows and columns. Since
$\|T^*P_R T\|_{\rm op}=\|P_R TT^*P_R\|_{\rm op}=O(\epsilon_0)$,
all singular values of $[T]$ differ from one by $O(\epsilon_0)$.

Now take
$$
 A=\left[U-\lambda\sum_{i=1}^d\sum_{0<j<J} u_{i,j}v_{i,j}^*\right],
 \qquad
 C_1=\left[\sum_{i=1}^d\sum_{0\le j<J} u_{i,j+1}v_{i,j}^*\right].
 \tag{12}
$$
The endpoint diagonal terms in $[T]$ vanish under deletion.
The interior sum in $A$ has norm one before multiplication by
$\lambda$, by disjointness on both sides. Therefore
$$
 \|A+C_1-[T]\|_{\rm op}
 \le\|U-U_0\|_{\rm op}+1-\lambda
 =O(B_0^{-1/2+o(1)}). \tag{13}
$$
In particular this bound has no factor for the number of chains
or their lengths. By (7) and (8), $A$ is **exactly** $[U]$
with the interior rectangles cleared to zero.

## 6. Entry bounds and rounding

For each connection in $C_1$ take the rectangle
$\mathcal A_{i,j+1}\times\mathcal B_{i,j}$ restricted to the
retained rows and columns. Before restriction these areas satisfy
$$
 c_1 N B^{20}
 \le |\mathcal A_{i,j+1}|\,|\mathcal B_{i,j}|
 \le C_1' N B^{41} \tag{14}
$$
for absolute positive constants $c_1,C_1'$. For interior indices
use $|\mathcal A_{i,j}|\asymp L/s_j$ and
$|\mathcal B_{i,j}|\asymp \sigma s_j$ by (8). For the first
connection use $|\mathcal B_{i,0}|=N_0$ and
$|\mathcal A_{i,1}|\asymp q$. For the last use
$|\mathcal A_{i,J}|=N_0$ and
$|\mathcal B_{i,J-1}|\asymp\sigma q$. The factor $\sigma\le B$
accounts for the upper exponent in (14).

All endpoint vectors are flat on their supports, just as the
interior vectors are. Thus (14) bounds the modulus of every entry
of $\sqrt N C_1$ by $O(dJ B^{-10})=O(B^{-8})$.
To make room for these corrections, multiply the current entries
of $A$ by $1-B^{-6}$ on each connection rectangle in turn, with
repeated multiplications on overlaps. Call the result $A'$.
Each operation replaces a matrix $X$ by $X-B^{-6}P X Q'$
with row and column projections $P,Q'$. Since $\|A\|_{\rm op}\le2$,
$$
 \|A'-A\|_{\rm op}\le 2((1+B^{-6})^{dJ}-1)=O(B^{-4}).
$$

Every entry of $M_1=\sqrt N(A'+C_1)$ belongs to the triangle
$\operatorname{conv}\mu_3$. Away from the connection rectangles
it is zero or a third root.
On a connection rectangle the part from $\sqrt N A'$ is zero or
a third root multiplied by a nonnegative number at most $1-B^{-6}$.
The remaining part has modulus $O(B^{-8})< B^{-6}/2$, so convexity
and the inscribed disk of radius $1/2$ prove the assertion.

Round the entries independently to third roots with means $M_1$,
calling the resulting matrix $H$. The variances are
$1-|(M_1)_{xy}|^2$. Outside the cleared rectangles each is
$O(B^{-4})$, since at most $dJ\le B^2$
shrinkages apply and the correction is $O(B^{-8})$. In each
row or column the cleared rectangles occupy $O(N/B^{20})$
places by disjointness and (10). Thus all row and column variance
sums are at most $D_1=O(n B^{-4})$, with $D_1\ge1$ taken as a
common upper bound.

Here is a trace bound with the dependence on the moment explicit.
For $X=H-M_1$ and integer $h\ge1$ we have
$$
 \mathbb E\operatorname{tr}((XX^*)^h)
 \le (4h)^{2h} n D_1^h .
$$
A term is a closed alternating walk on row and column labels with
$2h$ steps. Each edge must occur twice or more by centering.
There are at most $(2h)^{2h}$ equality patterns on the vertices.
For each labeling the absolute expectation is bounded by $2^{2h}$
times the product of variances over distinct edges since entries
are bounded by two. Keep only the factors on a spanning tree of
at most $h$ edges, using that variances are at most one. Summing
labels from the leaves to the root costs at most $D_1$ per edge
and $n$ for the root, after dropping distinctness constraints.
This proves the bound.

With $h=\lceil\log n\rceil$ choose a realization no larger in
trace than the expectation. It satisfies
$$
 \|H/\sqrt N-A'-C_1\|_{\rm op}
 \le 4h\, n^{1/(2h)}\sqrt{D_1/n}=O((\log n) B^{-2}).
$$
Together with (13) and $\sqrt{N/n}=1+O(d/n)$ this proves the
singular-value assertion in (1) since $A/2>c$.

## 7. The determinant of the same realization

For the Frobenius estimate compare directly with $A_0=[U]$.
The union of the cleared and connection rectangles has
$O(n B^{43})$ positions by (8), (14) and $dJ\le B^2$.
Inside that union $H/\sqrt n$ and $A_0$ differ entrywise by
at most $2/\sqrt n$. Outside it $H=\sqrt N A_0$ entrywise with
probability one because the mean is already a vertex of the
triangle. The change of normalization on those entries costs
$O(d^2/n)$ in squared Frobenius norm. Consequently, writing
$Y=H/\sqrt n$,
$$
 \|Y-A_0\|_F^2=O(B^{43}).
$$

Finally $I-A_0A_0^*$ is positive semidefinite of norm at most one
and rank at most $d$, by deleting $d$ columns of a unitary matrix
and then restricting the rows. Since $\|Y\|_{\rm op}=O(1)$,
$$
 \|YY^*-I\|_F^2=O(d+B^{43})=O(B^{43}).
$$
The eigenvalues $z_i$ of $YY^*-I$ sum to zero because $H$ has
unimodular entries. They are uniformly $o(1)$ by the singular-value
estimate. Summing $\log(1+z_i)=z_i+O(z_i^2)$ now gives
$-\log|\det Y|=O(B^{43})$, proving (1).
