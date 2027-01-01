# Vanishing relative gaps in the residue class of order 15

For any odd prime power $q\equiv2\bmod3$ with $q+1\ge1884$, set
$n=27q^2+6$. There is a ternary matrix $H$ of order $n$ with

$$
Q(H)=O(q^3),\qquad
0<1-\frac{D_3(n)}{n^{n/2}}=O(q^{-1}).
$$

In particular, for every sufficiently large real $x$ we may choose
$x\le b\le x+O(x^{61/80})$, $b\equiv15\bmod18$, and

$$
0<1-\frac{D_3(b)}{b^{b/2}}=O(x^{-1/2}).
$$

For this consequence put $y=\sqrt{(x-6)/27}$. There is a prime
$q\equiv2\bmod3$ in $[y,y+O(y^{21/40})]$. To see this apply
[Alweiss and Luo, Theorem 1.1](https://arxiv.org/pdf/1707.05437#page=4)
with exponent $0.525$ and a fixed $k$ large enough to ensure a
prime value among the forms $3(u+i\,k!)+2$, $1\le i\le k$.
For primes at most $k$ the forms coincide modulo the prime and
are not identically zero. For a larger prime at most $k$ residues
are forbidden. This gives admissibility. Use the interval
$[X-X^{21/40},X]$ with $X=\lceil y/3+2y^{21/40}\rceil$.
The resulting prime gives $b=27q^2+6=x+O(x^{61/80})$ with $b\ge x$.
Since $q$ is odd, $b\equiv15\bmod18$. The
Eisenstein norm obstruction in the [main note](README.md) gives
strict inequality from Hadamard's bound at all these orders.

The key change is to use $27$ rows per ordinary point and only
six rows on the border. The sum of the direction matrices is a
partial isometry times $\sqrt{27}$. The six border coordinates
supply exactly its missing rank. The [finite criterion](criterion.md)
motivates the small matrices below. We give the list construction
explicitly to avoid an unspecified threshold for $q$.

## 1. A partial isometry on the ternary cube

Use $G=\mathbb F_3^3$. For a function $g$ on $G$ write
$[g]_{u,v}=g(u-v)$. The characters with entries
$\omega^{-\xi\cdot u}$ diagonalize $[g]$ with eigenvalues
$\widehat g(\xi)=\sum_{u\in G}g(u)\omega^{\xi\cdot u}$.
Put $\delta=\omega-\omega^2$ and define

$$
 z(x,y,b)=\omega^{x^2-y^2},\qquad
 f(x,y,b)=z(x,y,b)\,\omega^{c(x,y,b)}.
$$

Here $c$ vanishes except at the following seven points.

| Point | Value of $c$ |
|---|---:|
| $(x,2,2)$ for any $x$ | $2$ |
| $(2,0,1),(2,1,2)$ | $1$ |
| $(2,0,2),(2,1,1)$ | $2$ |

Let $Z=[z]$, $F=[f]$, $A=F-Z=\delta [a]$. The nonzero entries
of $a$ are

$$
a(x,2,2)=\omega^{x^2},\qquad
\begin{pmatrix}
 a(2,0,1)&a(2,0,2)\\
 a(2,1,1)&a(2,1,2)
\end{pmatrix}
=\begin{pmatrix}-1&\omega^2\\ \omega&-\omega^2\end{pmatrix}.
$$

In particular $\sum a=3\omega$. To verify the spectrum, use

$$
\widehat a(u,v,w)
=\omega^{2v+2w}\sum_x \omega^{x^2+ux}
+\omega^{2u}\bigl[(-1+\omega^{1+v})\omega^w
+\omega^2(1-\omega^v)\omega^{2w}\bigr].
$$

The inner sum is $\delta\omega^{-u^2}$ by completing the square.
Substituting $u=0,1,2$ gives the following three matrices for
$\widehat a(u,v,w)/3$, with rows $v$ and columns $w$ in that order.

$$
\begin{pmatrix}
\omega&-\omega&0\\
\omega^2&0&-\omega^2\\
\omega^2&\omega&1
\end{pmatrix},\qquad
\begin{pmatrix}
1&-1&0\\
\omega&0&-\omega\\
\omega&1&\omega^2
\end{pmatrix},\qquad
\begin{pmatrix}
-\omega&0&\omega\\
-\omega&\omega&0\\
-\omega^2&-\omega&-1
\end{pmatrix}.
$$

Let $U$ be the $27\times6$ matrix of the six unnormalized characters
at the zero entries in these tables. All other eigenvalues of $A$
have modulus $3\sqrt3$, and therefore

$$
AA^*=A^*A=27I-UU^*,\qquad AU=A^*U=0,\qquad U^*U=27I_6. \tag{1}
$$

## 2. Writing $A$ as a bounded sum of direction matrices

We use the following two elementary sums of six members of $BH(27,3)$.
Here $e_i$ denotes a coordinate vector and $\eta\in\mu_3$.

* For distinct $i,i'$ and distinct $j,j'$ we can obtain
  $\pm\delta\eta(e_i-e_{i'})(e_j-e_{j'})^{\mathsf T}$.
  Permute the rows and columns of the Fourier matrix of $G$ to put
  the submatrix $\left(\begin{smallmatrix}1&1\\1&\omega^2\end{smallmatrix}\right)$
  on these indices. Such a submatrix uses the zero vector and two
  vectors with dot product $2$. For this matrix $W$, the double
  difference $(I-P)W(I-Q)$ with the indicated row and column
  transpositions has coefficient $\omega^2-1=\delta\omega$ on
  the desired rectangle. Scale by a cube root and interchange the
  two rows if needed. In its four-term expansion replace each
  negative term $-T$ by $\omega T+\omega^2T$.
* We can also obtain $\pm3\eta e_i e_j^{\mathsf T}$. Use the same
  double difference, now with diagonal matrices $P,Q$ multiplying
  just row $i$ and column $j$ by $\omega,\omega^2$ respectively
  for the positive sign, or by $\omega,\omega$ for the negative
  sign. The scalar factors are $3$ and $-3\omega$. Adjust the
  overall phase as before.

The matrix $B=[a]-3\omega I$ has zero row and column sums. Fix
one index $o$. Then

$$
B=\sum_{i,j\ne o}B_{ij}(e_i-e_o)(e_j-e_o)^{\mathsf T}.
$$

Each row of $B$ uses at most ten signed cube roots counted with
multiplicity. The first construction expresses $\delta B$ using
at most $6\cdot26\cdot10$ matrices, in groups of six. The remainder
$3\delta\omega I$ uses at most $12\cdot27$ matrices by the second
construction since $\delta\omega=\omega^2-1$. Thus $A$ is a sum of
$L\le1884$ members of $BH(27,3)$ with $6\mid L$.

## 3. Good directions and the six border rows

Let $K$ be the order-nine difference matrix on $\mathbb F_3^2$
with entries given by $\omega^{x^2-y^2}$ on differences $(x,y)$.
Then $KK^*=9I$ by orthogonality of the nontrivial linear characters
obtained by differencing the quadratic form. We have $Z=K\otimes J_3$.
With $R=I_3+\omega(J_3-I_3)$ and $P$ a cyclic permutation of order
three, use the six matrices

$$
 K\otimes RP^j,\qquad K\otimes\overline R P^j
 \qquad (j=0,1,2).
$$

They are members of $BH(27,3)$ and sum to zero. Each satisfies
$TZ^*+ZT^*=0$ since the order-three factors have purely imaginary
constant row sums. As $6\mid q+1$, for $q+1\ge1884$ the list from
§2 can be completed with these sextets. Assign its $q+1$ matrices
$T_s$ to the directions of $\mathrm{AG}(2,q)$. Thus

$$
\sum_s T_s=A,\qquad T_sZ^*+ZT_s^*=0
\quad\text{except for at most }1884\text{ directions}. \tag{2}
$$

Use the line matrices $B_s$ and $N=q^2$ as in the main note. Set

$$
 H=\begin{pmatrix}
 \sum_s B_s\otimes T_s+I_N\otimes Z & \mathbf1_N\otimes U\\
 \mathbf1_N^{\mathsf T}\otimes U^*&J_6
 \end{pmatrix}.
$$

The ordinary diagonal blocks equal $A+Z=F$ and all other entries
are ternary as well.

## 4. Bounding the error

For each direction there are $q-1$ nonconstant line modes on
which the matrix acts by $qT_s+Z$. In these modes the Gram error
relative to $nI$ is

$$
q(T_sZ^*+ZT_s^*)+ZZ^*-6I.
$$

All matrices within this expression have fixed size and bounded
entries. By (2), the squared Frobenius norm is $O(1)$ for all
ordinary directions and $O(q^2)$ for the bounded list from §2.
Their total over the modes is $O(q^3)$.

On the normalized constant mode together with the border, the
matrix acts by

$$
 q\begin{pmatrix}A&U\\U^*&0\end{pmatrix}
 +\begin{pmatrix}Z&0\\0&J_6\end{pmatrix}.
$$

By (1) the first coefficient has Gram matrix $27I_{33}$. Thus this
last fixed-size space contributes $O(q^2)$ to the squared Frobenius
norm of the Gram error. This proves $Q(H)=O(q^3)$.

Finally, write the eigenvalues of $(HH^*-nI)/n$ as $\epsilon_i$.
They sum to zero and $\sum_i\epsilon_i^2=2Q(H)/n^2=O(q^{-1})$.
In particular $\max_i|\epsilon_i|=o(1)$. Taylor's formula gives

$$
\log\frac{|\det H|^2}{n^n}
=\sum_i\log(1+\epsilon_i)
=-\tfrac12\sum_i\epsilon_i^2+
 O\left(\max_i|\epsilon_i|\,\sum_i\epsilon_i^2\right)=O(q^{-1}).
$$

This gives the claimed deficit.
