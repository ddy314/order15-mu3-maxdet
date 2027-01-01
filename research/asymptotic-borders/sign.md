# Ternary Hadamard matrices from symmetric conference matrices

Let $\mu_3=\{1,\omega,\omega^2\}$, with $\omega=\exp(2\pi i/3)$.
A $BH(n,3)$ is an $n$-by-$n$ matrix over $\mu_3$ with Gram $nI$.

**Theorem.** If $C$ is symmetric of order $v$, with zero diagonal,
off-diagonal entries in $\mu_3$ and $CC^*=(v-1)I$, there is a
$BH(18v,3)$. In particular there is a $BH(18(q+1),3)$ for every
prime power $q\equiv1\bmod3$.

The construction pairs a row block using $C$ with one using
$\bar C$. To make the diagonal blocks cancel exactly in the mixed
Gram terms we first realize a change of sign with four matrices
of order three.

## 1. The sign identity

With row and column indices in $\mathbb F_3$, set
$$
 P_{zx}=\omega^{zx},\qquad N_{zy}=\omega^{z^2+zy},\qquad
 P'_{zx}=\omega^{-zx+2x^2},\qquad N'_{zy}=\omega^{-z^2+zy-2y^2}.
$$
These are all ternary Hadamard matrices. Write
$\delta=\omega-\omega^2$. Completing the square gives
$$
 (P^*N)_{xy}=\delta\,\omega^{-(y-x)^2},\qquad
 (P'^*N')_{xy}=-\delta\,\omega^{(y+x)^2-2x^2-2y^2}.
$$
Here the two quadratic sums are $1+2\omega=\delta$ and
$1+2\omega^2=-\delta$, and $4=1$ in $\mathbb F_3$. Thus
$P'^*N'=-P^*N$. The unitary $U=P'P^*/3$ satisfies
$$
 UP=P',\qquad UN=-N'. \tag{1}
$$

## 2. Two Hadamard matrices of order 18

Use the order-six matrix $H=(\omega^{e_{ij}})$ given by the
following exponents, with indices $1,\dots,6$.
$$
 (e_{ij})=
 \begin{pmatrix}
 0&0&0&0&0&0\\
 0&0&1&1&2&2\\
 0&1&0&2&2&1\\
 0&1&2&0&1&2\\
 0&2&2&1&0&1\\
 0&2&1&2&1&0
 \end{pmatrix}.
$$
The difference between any two distinct rows contains each residue
twice, so $HH^*=6I$. Indeed on the last five indices the entries
of exponent one form a five-cycle and those of exponent two its
complement. For two of these rows the two corresponding diagonal
positions give opposite nonzero differences, and of the other
three positions one gives zero and the other two opposite differences.
The first column contributes the other zero.

Form $T$ in six-by-six blocks of order three by putting
$T_{ij}=H_{ij}N'$ for $i\le3$ and $T_{ij}=H_{ij}P$ for $i>3$.
This is a $BH(18,3)$ since it is a block diagonal product of
the six small matrices with $H\otimes I_3$. Put
$$
 W=\begin{pmatrix}
 0&I_3\otimes U\\ -I_3\otimes U^*&0
 \end{pmatrix},\qquad F=WT .
$$
The matrix $W$ is unitary and skew-Hermitian. By (1) the blocks
of $F$ in row $i\le3$ are $H_{i+3,j}P'$, and in row $i>3$
they are $H_{i-3,j}N$. Thus $F$ too is a $BH(18,3)$.

Let $E_+,E_-$ be the diagonal projections onto the first and last
nine coordinates and put $T_\pm=E_\pm T$. Since
$WE_-=E_+W$ and $W^*=-W$, we have
$$
 T_+F^*+FT_-^*=18(E_+W^*+WE_-)=0 . \tag{2}
$$
Also $T_\pm T_\pm^*=18E_\pm$ and $T_+T_-^*=0$.

The same $T,F,W$ are the local matrices used in the
[uniform existence theorem](inflation.md).

## 3. The lift

Take
$$
 X=C\otimes T_+ + \bar C\otimes T_- + I_v\otimes F .
$$
This matrix is ternary, since $C$ has zero diagonal and the two
row halves have disjoint support. By symmetry $C^*=\bar C$, so
the cross terms with $I_v\otimes F$ vanish by (2) and its adjoint.
The other cross terms vanish by $T_+T_-^*=0$. Hence
$$
 XX^*=18(v-1)I_v\otimes(E_++E_-)+18I_{18v}=18vI_{18v}.
$$

For the prime-power assertion take a multiplicative character
$\chi$ of order three on $\mathbb F_q^\times$, extended by zero.
The array $\chi(x-y)$ is symmetric since $\chi(-1)=1$. Border it
with ones and use a zero corner. Before bordering every row has
sum zero, squared length $q-1$ and inner product $-1$ with every
other row. For the last fact use that $(x-z)/(y-z)$ runs over
$\mathbb F_q\setminus\{1\}$ when $z\ne y$. This gives the required
conference matrix of order $q+1$.


## 4. A general pair construction

In fact let $A,B$ be two commuting square matrices with entries
in $\{0\}\cup\mu_3$ of order $v$, with complementary supports
(exactly one nonzero in each position), and satisfying
$$
 AA^*+BB^*=A^*A+B^*B=vI .
$$
Put $F_\pm=E_\pm F$. A ternary Hadamard matrix is then given by
$$
 A\otimes T_+ + A^*\otimes T_- + B\otimes F_+ + B^*\otimes F_- .
$$
Indeed in the upper and lower row halves the terms from $T,T$
and $F,F$ give $18(AA^*+BB^*)$ and $18(A^*A+B^*B)$ respectively,
tensored with the respective projections. Mixed terms within one
half vanish since $W$ is off-diagonal in the two halves,
so $T_\pm F_\pm^*=0$. The upper-to-lower mixed block vanishes by
$AB=BA$ and $T_+F_-^*+F_+T_-^*=0$, and so does its adjoint.
In particular a conference matrix of this kind need not be
symmetric, by taking $B=I$.

## 5. Why the row exchange first works at 18

Suppose $T,F\in BH(b,3)$ and $F=WT$ where $W$ is a skew-Hermitian
unitary with at least one zero entry. If $b>1$, then $9\mid b$.

Set $\pi=1-\omega$. Orthogonality of any two rows of a ternary
Hadamard matrix forces the three possible phase differences to
occur equally often. Thus $3\mid b$, and in each matrix all row
exponent sums are equal modulo three. Since
$\omega^j\equiv1-j\pi\bmod\pi^2$ and $(\pi^2)=(3)$, all entries
of $FT^*=bW$ are congruent modulo three. One entry is zero, so
the whole matrix is divisible by three in $\mathbb Z[\omega]$.

If $3$ divides $b$ only once, every entry of $W$ can now be
reduced modulo $\pi$ by cancelling the three in the denominator.
Reducing $WT=F$ gives $W\mathbf1=\mathbf1$ over $\mathbb F_3$.
This contradicts $W^2=-I$.

In a row exchange between two equal halves $b$ is even and the
two diagonal blocks of $W$ vanish. Hence $18\mid b$, and Section 2
attains the minimum. This restriction concerns the exchange identity.
