# Two matrices on the matched positions

We give a construction that passes the [matching test](pairs.md)
by design. At 134 the remaining task is to find two matrices of
order **22**. Their supports are complementary outside eleven
two-by-two blocks. Each column is subject to six linear equations.
Only the inner products between different labels remain to be checked
once the column conditions and lengths hold.

We prove that **21 compatible labels force the last one**. More
generally a rank test recovers up to six missing labels uniquely
if possible. We give a complete example at 38 and a
[construction of 80 orthogonal rows at 134](matched.md).
At 134 we realize every label separately with the same starting
rows and four of them simultaneously.

## 1. Data and criterion

Let $u\equiv3\bmod4$ be positive. Put

$$
m=2u,\qquad k=(u+1)/2,\qquad n=12u+2,\qquad
q=(3u-1)/2.
$$

Assume the symmetric conference matrix of the
[involution theorem](involution.md) is available at $q$.
Write $F_j=I_{j/2}\otimes F$ for even $j$, where
$F=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$,
and put $P=F_m$. A monomial block will mean a two-by-two matrix
with one sixth root in each row and column, the other entries zero.

Use matrices $V$ of size $m\times m$ and $W_+,W_-$ of size
$k\times m$, all in monomial blocks, with

$$
VV^*=u I_m,\qquad W_tW_t^*=u I_k\quad(t=+1,-1).
$$

For instance each $W_t$ can consist of $k/2$ block rows of $V$,
with an independent permutation of column pairs and independent
swaps within pairs.

Let $J$ be any set of labels from $0,\ldots,m-1$, and $E_J$ the
matrix consisting of the corresponding columns of $I_m$. For
each sign $t$ choose a matrix $N_t$ of size $m\times |J|$ with
entries zero or sixth roots. Use absolute values entrywise in

$$
|P E_J|+|N_+|+|N_-|=\mathbf1,\qquad
Q_t=-2P E_J+3N_t,\qquad U_t=W_t P. \tag{1}
$$

Here $\mathbf1$ is all ones. Thus a column uses two exceptional
positions, with all other positions divided between the two signs.

**Criterion.** In the construction below, the labels in $J$ give
$3|J|$ further orthogonal rows if and only if, for both signs,

$$
U_t N_t =2 W_t E_J, \tag{2}
$$

$$
Q_t^*Q_t+12 E_J^* W_t^* W_t E_J=n I. \tag{3}
$$

The diagonal in (3) simply requires $u-1$ nonzeros per column of
each $N_t$. At 134 the initial 68 rows therefore take three more
rows at a time, with ten nonzeros in each of two columns of length
22 per label. All 22 labels give a full matrix.

### Proof and explicit rows

Set $s=3u+1=m+2k$, $r=6u$, $\omega=e^{2\pi i/3}$. Use the
involution theorem with $A=F_s$ and $T$ formed by stacking

$$
PV\otimes(1,1,1),\qquad
U_+\otimes(1,\omega,\omega^2),\qquad
U_-\otimes(1,\omega^{-1},\omega^{-2}).
$$

Each is flat by the monomial blocks. Fourier orthogonality gives
$TT^*=rI$. This constructs $2s$ rows. The first block passes the
matching test since $P(PV)P/2=VP$ is flat.

For each $h\in J$ use three columns $d^{h,a}$ of length $r$,
$a=0,1,2$. With inner coordinate $l=0,1,2$, put

$$
d^{h,a}_{j,l}=P_{jh}(1-2{\bf1}_{l=a})+
\sum_{t=\pm1}(N_t)_{jh}\,\omega^{t(a-l)}.
$$

Use $h$ itself as the index on columns of $N_t,Q_t$.
Equation (1) gives flatness. Set $c=-F_sTd^{h,a}/2$ and append the
row $(c^*,c^*,(d^{h,a})^*)$. This makes it orthogonal to the initial
rows. The three parts of $c$ are

$$
-VP e_h,\qquad
-\omega^{ta}F_k U_t (Q_t)_h/2\quad(t=+1,-1).
$$

The first part is flat. Equation (2) is equivalent to
$U_tQ_t=2W_tE_J$, giving flatness of the other two. Conversely,
if they are flat, reduce modulo 3, where 2 is invertible.
Since $Q_t\equiv P E_J$, after removing the factors $-\omega^{ta}$
the last two parts reduce to $F_k W_t e_h$. The latter are flat
and the six units have distinct residues modulo 3 in the Eisenstein
ring. Thus equality holds over the ring, which proves (2).

For the inner products take the adjoints of the new rows. The
matrix of inner products from index $a$ to index $b$ is

$$
\frac n3 I+\frac13\sum_{t=\pm1}\omega^{t(b-a)}
 \left(Q_t^*Q_t+12E_J^*W_t^*W_tE_J\right).
$$

Indeed the two copies of the first part of $c$ contribute $4u I$
and the constant part on triples in $d$ contributes $2I/3$.
The other parts follow from the length-three Fourier transform.
Fourier inversion now proves the criterion. Each column of $W_t$
has squared length $k/2$, so (3) requires
$8+9|\operatorname{supp}(N_t)_h|+6k=n$ as asserted.

## 2. Recovery from the two smaller matrices

Suppose (1)–(3) hold. Denote the missing labels by $L$.
For each sign omit the subscript $t$ and put

$$
R=nI_m-6U^*U-QQ^*.
$$

By (2)–(3), $Q^*(I+3U^*U)Q=nI$. Since $UU^*=2uI$,

$$
n(I+3U^*U)^{-1}=nI_m-6U^*U.
$$

Conjugating by the positive square root of $I+3U^*U$ shows that
$R$ is positive semidefinite of rank $|L|$. Also

$$
URU^*=4W E_L E_L^*W^*.
$$

Indeed $UQ=2W E_J$ and $WW^*=uI$. For a completion the missing
columns $Q_L$ must therefore satisfy

$$
R=Q_L Q_L^*,\qquad R U^*=2Q_L(W E_L)^*. \tag{4}
$$

If both $W_+ E_L$ and $W_- E_L$ have full column rank, (4)
determines both $Q_L$ uniquely. It suffices to recover them and
check (1)–(3). This can treat $k$ missing labels if the two rank
conditions hold.

**One missing label always completes.** Let it be $h$. For each
sign, rank one and the identity for $URU^*$ give $R=bb^*$ with
the phase uniquely chosen so that $Ub=2We_h$. Then (4) holds
with $b$ in place of $Q_L$. As $We_h$ has a unit entry,
$2b$ is integral. The diagonal of $R$ is integral, hence $b$ is
integral as well. Indeed a norm divisible by four forces divisibility
of the element by two, since 2 is inert.

Reducing (4) modulo 3 and using $Q\equiv P E_J$ gives

$$
R\equiv P e_h e_h^*P,\qquad b\equiv P e_h\pmod3.
$$

We check the actual sizes for the two signs together.
On any row outside the exceptional pair of $h$, both diagonal
entries of $R_+,R_-$ are multiples of nine. Their sum is nine.
In the pair, each is 4 modulo nine and the sum is eight.
For clarity, if $d$ of the two exceptional entries of a row of $P$
belong to the supplied columns, the diagonal for sign $t$ is

$$
n-6k-4d-9a_t,\qquad a_++a_-=m-1-d,
$$

where $a_t$ counts the supplied nonzeros of $N_t$ in that row.
Use $d=2$ outside the pair and $d=1$ inside it.

Thus outside the pair one entry of the two missing columns is
zero and the other is three times a unit. Inside the pair each
has norm four, and its residue gives exactly $-2P_{jh}$.
This proves (1) for the new columns. Their prescribed images under
$U$ give (2). Finally the full matrix $[Q\ b]$ has row Gram
$n(I+3U^*U)^{-1}$, so the square weighted Gram identity gives (3).
This proves existence and uniqueness for the fixed labels.

## 3. A complete example at 38

Here $u=3$, $q=4$, $m=6$, $k=2$. Take $V$ to be the Fourier
matrix of order three tensored with $I_2$ and
$W_+=W_-=[I_2\ I_2\ I_2]$. Let $Z$ cycle the three successive
pairs, preserving the order inside each pair. Use all labels and

$$
N_+=PZ,\qquad N_-=PZ^{-1}.
$$

These have complementary supports off the diagonal blocks, and
$W_t Z=W_t$ proves (2). Since $Z+Z^*=W_t^*W_t-I$,

$$
Q_t^*Q_t=2(13I-6(Z+Z^*))=38I-12 W_t^*W_t.
$$

This proves (3) and completes the construction. The
[order-134 example](matched.md) uses the same equations with a
different, explicit monomial matrix.
