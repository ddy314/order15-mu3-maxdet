# The exact asymptotic upper limit at orders two modulo three

Put $\mu_3=\{1,\omega,\omega^2\}$, $\omega=\exp(2\pi i/3)$, and
write $D_3(n)$ for the largest determinant modulus of a square
matrix over $\mu_3$ of order $n$.

**Theorem.** One has
$$
 \limsup_{\substack{n\to\infty\\ n\equiv2\bmod3}}
 \frac{D_3(n)}{n^{n/2}}=\frac{\sqrt{1029}}{16e}.                \tag{1}
$$
More precisely, at every order $n=12q^2+2$ with $q$ a power of
three with $q\ge27$, there is a ternary matrix $H$ with
$$
 |\det H|^2=\frac{1029}{256}(n-2)^n .                           \tag{2}
$$
This is within a factor $1+O(1/n)$ of the optimal squared
determinant at those orders.

The upper bound in (1) is
[Munemasa and Núñez Ponasso, Theorem 2 and §4](https://arxiv.org/pdf/2611.27591).
Their four-block formula has squared ratio
$1029/(256e^2)+O(1/n)$ to the Hadamard bound. We prove (2).
Dividing by $n^n$ and using $(1-2/n)^n=e^{-2}(1+O(1/n))$
then proves both assertions. This does not give a limit over all
orders in the residue class. The [dense construction](four-dense.md)
gives an explicit decomposition for $q\ge27$ and reaches the same
upper limit along orders with vanishing relative gaps.

## 1. What to build before adding two rows and columns

Write $m=n-2$. On four large equal groups, the desired Gram
matrix $mI-J+3\bigoplus J_{m/4}$ has three eigenvalues $7m/4$ and one $3m/4$ on the group constants, with all
others $m$. Here and below $J$ denotes a matrix of ones.
A border of width two can supply two independent directions
of squared norm $m$. This suggests removing two *ordinary*
directions before bordering, while keeping the four distinguished
ones unchanged.

The resulting singular matrix should have two flat null vectors
on each side, with entries in $\mu_3$. We first construct it at
$m=12$. To enlarge it we prove that a small ternary matrix can
be written as a sum of ternary Hadamard matrices, then use each
summand on a different parallel class of lines. This preserves
the four distinguished directions and both null vectors at any scale.

## 2. A twelve-dimensional model

Define the symmetric matrix
$$
 X=\begin{pmatrix}
 0&1&\omega&\omega^2\\
 1&0&\omega^2&\omega\\
 \omega&\omega^2&0&1\\
 \omega^2&\omega&1&0
 \end{pmatrix}.
$$
One has $XX^*=X^*X=4I_4-J_4$ by multiplication.
For $z=\omega^j$ write $P_z$ for the permutation sending a
function $f(x)$ on $\mathbb F_3$ to $f(x+j)$. Define $L$ in
four groups of size three by
$$
 L_{ii}=\omega^2 J_3,\qquad
 L_{ij}=P_{X_{ij}}+\omega(J_3-P_{X_{ij}})\quad(i\ne j).
$$
All entries are third roots. Each row and column has exponent
sum $3\cdot2+3\cdot2=12$, in particular zero modulo three.

Split each triple into the functions $1,\omega^x,\omega^{-x}$.
The three resulting matrices of order four are
$$
 B=3\omega^2 I+(\omega-\omega^2)(J-I),\qquad
 (1-\omega)X,\qquad (1-\omega)\overline X .
$$
The first acts by $3\omega$ on the all-ones vector and by
$4\omega^2-\omega$ on its orthogonal complement. Their
squared moduli are 9 and 21. Each remaining matrix has Gram
$3(4I-J)$ on both sides. Consequently the squared singular
values of $L$ are
$$
 \underbrace{21,21,21,9}_{\text{four group constants}},
 \quad\underbrace{12,\ldots,12}_{6},\quad 0,0.                 \tag{3}
$$
Both $L$ and $L^*$ annihilate the two orthogonal ternary
vectors $u_\pm(i,x)=\omega^{\pm x}$.

## 3. Writing a prescribed matrix as a sum

A ternary Hadamard matrix of order $b$ is a ternary matrix
$A$ with $AA^*=bI$. We use the following general fact, related to the
[sum representation for matrices divisible by the ramified prime](criterion.md).

**Lemma.** Suppose such an $A$ exists, $b>1$. A ternary
matrix $T$ of order $b$ is a sum of ternary Hadamard matrices
of that order if and only if its row exponent sums are all
equal modulo three and its column exponent sums are all equal
modulo three. Moreover, every sufficiently large number of
summands congruent to one modulo three is possible.

Let $E=\mathbb Z[\omega]$ and $\pi=1-\omega$. Write
$F(T)$ for the array of exponents over $\mathbb F_3$.
Modulo $\pi^2$ we have $T\equiv J-\pi F(T)$.
For a Hadamard matrix, every difference of two distinct
rows of the exponent array is balanced. Thus the exponent
sums are equal on the rows, and likewise on columns.
In a sum representing $T$ the number of terms must be one
modulo three by reduction modulo $\pi$. Since $3E=\pi^2 E$,
reduction modulo $\pi^2$ gives the necessity.

For sufficiency take the $E$-span of all ternary Hadamard
matrices of order $b$. It is closed under row and column
permutations and multiplication of any row or column by
$\omega$. Subtracting a row-scaled matrix from $A$ and doing
the same with one column shows the span contains a single
entry $\pi^2 A_{ij}$ in position $ij$, with zero elsewhere.
It therefore contains $3E^{b\times b}$.

Scale one column of $A$ and then one row so its two common
exponent sums match those of $T$. This is possible since
$3\mid b$, so each scaling leaves the other requirement
unchanged. Now $F(T)-F(A)$ has zero row and column sums.
Such arrays are spanned over $\mathbb F_3$ by rectangles
$(e_i-e_j)(e_k-e_l)^T$, as one sees by fixing $j=l=b$.

Some alternating rectangle sum of $F(A)$ is nonzero, since
otherwise every row difference would be constant. With the
corresponding row and column transpositions $P,Q$,
$(I-P)A(I-Q)$ is a scalar times the corresponding rectangle.
The scalar is divisible by $\pi$ but not by $\pi^2$.
Permuting positions gives all rectangles times $\pi$ modulo
$\pi^2$. This suffices to represent $T-A$ modulo $\pi^2$,
and the single-entry operation above removes the error exactly.

Finally all $E$-linear combinations are ordinary sums.
Powers of $\omega$ can be absorbed into the matrices and
$-A=\omega A+\omega^2 A$. Adding copies of
$A+\omega A+\omega^2 A=0$ proves the last assertion.

### A self-contained order-twelve example

For use in the lemma take the group
$\mathbb F_2^2\times\mathbb F_3$. Label the three nonzero
elements of the first factor $x_i$, $i\in\mathbb F_3$.
Use the exponent function
$$
 f(0,t)=-t^2,\qquad f(x_i,t)=t^2+it-i^2.
$$
The matrix with entries $\omega^{f(g-h)}$ is ternary Hadamard.
Indeed its eigenvalues in the character basis are the Fourier
coefficients of $\omega^f$. Summing first against $\omega^{kt}$
gives $(\omega-\omega^2)\omega^{k^2}$ times a vector with
value $-1$ at zero, 1 at $x_k$ and $\omega$ at the two other
points. This follows by completing the square and using
$-(i+k)^2-i^2=k^2+(i-k)^2$ in $\mathbb F_3$.
A character of $\mathbb F_2^2$ taking value 1 at $x_k$ cancels
the first two terms and agrees on the other two. One taking
value $-1$ there cancels the last two and adds the first two
with the same sign. All eigenvalues have modulus $2\sqrt3$.

## 4. Enlarging the model

Let $q$ be a sufficiently large power of three. The lemma
and §2 allow us to write
$$
                      L=\sum_s A_s
$$
with one ternary Hadamard matrix of order twelve per direction
$s$ of the affine plane $\mathbb F_q^2$. There are $q+1$
directions. For each $s$ let $R_s$ be the relation matrix
of lying on the same line of direction $s$, including the
diagonal. Form
$$
                  C=\sum_s R_s\otimes A_s .
$$
The diagonal blocks are $L$ and all other blocks are single
$A_s$, so $C$ is ternary. In fact this construction applies
to any $T$ satisfying the lemma, with its own block size.

Each $R_s/q$ is the orthogonal projection onto functions
constant on lines of direction $s$. For distinct directions
$R_sR_t=J$, since two such lines meet once. Thus apart from
the common constants their images are mutually orthogonal
and exhaust the space, by $1+(q+1)(q-1)=q^2$.

On constants in the plane, $C$ acts by $qL$. On each of the
other $q-1$ dimensions for direction $s$ it acts by $qA_s$.
With $m=12q^2$, its squared singular values are consequently
$$
 7m/4\ \text{three times},\qquad 3m/4\ \text{once},\qquad
 m\ \text{with multiplicity }m-6,\qquad 0,0.
$$
The columns of $U=(\mathbf1_{q^2}\otimes u_+,\,
\mathbf1_{q^2}\otimes u_-)$ span both null spaces and
$U^*U=mI_2$.

## 5. The two missing directions

For any ternary matrix $D$ of order two use
$$
 H=\begin{pmatrix} C&U\\ U^*&D\end{pmatrix}.
$$
On the common orthogonal complement of the null vectors we
retain the nonzero singular values of $C$. In the orthonormal
basis supplied by $U/\sqrt m$ and the two border coordinates,
the remaining block is
$$
               \begin{pmatrix}0&\sqrt m\,I_2\\
                            \sqrt m\,I_2&D\end{pmatrix}.
$$
Its determinant modulus is $m^2$, independently of $D$.
Thus
$$
 |\det H|^2=(7m/4)^3(3m/4)m^{m-6}m^4
           =\frac{1029}{256}m^{m+2},
$$
which proves (2).

One can also see the extremal geometry directly. In $HH^*$
the principal matrix on the original $m$ indices is exactly
$mI-J+3\bigoplus_{i=1}^4J_{m/4}$ after grouping by the first
index of §2. Indeed $UU^*$ restores the two missing eigenvalues
to $m$, and the exceptional four-dimensional space consists
of the group constants. Only the last two rows and columns
of the Gram matrix need depart from the prescribed pattern.
