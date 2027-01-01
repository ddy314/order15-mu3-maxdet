# A finite construction criterion for the affine plane

Fix the block size $b$ and the border width $h$, both positive.
Allow the entire family of the [inverse theorem](spread-obstruction.md).
Can we attain determinant ratios tending to one as the order of the
plane grows? The following test has no variable plane size in it.

**Theorem.** Suppose $b>1$. Such a sequence exists if and only if
one can choose all the following data, where $\pi=1-\omega$.

1. Choose a $b\times b$ Eisenstein matrix $A$ divisible entrywise by
   $\pi$ and ternary blocks $U,V$ of sizes $b\times h,h\times b$ with
   $$
   AA^*+UU^*=A^*A+V^*V=bI_b,\qquad U^*U=VV^*=bI_h.
   $$
   The row sums of $A$ must be congruent to one another modulo $3$,
   and the column sums must be congruent to one another modulo $3$.
2. Choose a ternary $b\times b$ matrix $F$. For $Z=F-A$, the set
   $$
   \mathcal T=\{T\in BH(b,3): TZ^*+ZT^*=0\}
   $$
   must have zero in its convex hull.

There are only finitely many choices, since each entry of $A$ has
squared modulus at most $b-h$. If the test passes, **every** sufficiently
large prime power $q\equiv2\bmod3$ gives a matrix of order $n=bq^2+h$
with $Q=O_{b,h}(q^3)$ and determinant ratio $1-O_{b,h}(1/q)$.
If it fails, all matrices in this family have $Q=\Omega_{b,h}(q^4)$.
For odd $n$ the positive case has best possible order of energy in
this family by the inverse theorem.

The condition on the convex hull is equivalent to having a nonempty
**multiset** in $\mathcal T$ summing to zero. Indeed represent each
Eisenstein coordinate by its two integer coefficients. A convex
combination of minimal support giving zero has affinely independent
support, so its coefficients solve a rational linear system uniquely.
Clear denominators. The reverse implication follows by averaging.

## 1. Necessity

Use §§1–2 of the inverse theorem along a sequence with $Q=o(q^4)$.
Eventually the $T_s$ are Hadamard and $A=\sum_s T_s$ satisfies the
identities in the test. We have $q\equiv2\bmod3$ and $A\equiv0\bmod\pi$.
Orthogonality of two ternary rows implies that their entrywise phase
ratios use all three roots equally often. Thus the two exponent sums
are equal modulo three. Since $\omega^j\equiv1-j\pi\bmod3$, the two
row sums are congruent modulo three. The same holds for columns and
is preserved by summation.

The typical values $F,U,V$ and $A$ take only finitely many values,
so fix them along a subsequence. All but $o(q)$ of the $q+1$ blocks
belong to $\mathcal T$, and the mean of the entire list tends to
zero since its sum is $A$. Taking a subsequential limit of the
relative frequencies gives the stated convex combination.

## 2. A sum of ternary Hadamard matrices

We prove a representation fact. If $BH(b,3)$ is nonempty and
$b>1$, then **every** $A$ satisfying the three congruence conditions
in the test is a finite sum of members of $BH(b,3)$, repetitions
allowed. Indeed $-T=\omega T+\omega^2T$ and multiplying by a third
root preserves the set. Thus all $\mathbb Z[\omega]$-linear combinations
are admissible sums.

Fix one such matrix $T$, so $3\mid b$. Its row and column permutations
and all individual row or column phase changes are available. Write
$A=\pi B$, and work first modulo $\pi^2$, equivalently modulo $3$.
Over $\mathbb Z[\omega]/(\pi)=\mathbb F_3$, the row sums of $B$
are a common scalar, and the column sums are another common scalar.
Subtracting the result of multiplying one column of $T$ by $\omega$
from $T$ gives, modulo $\pi^2$, the matrix $\pi$ times that column
of the all-ones matrix, zero elsewhere. This adjusts every row sum
of $B$ by one without changing its column sums modulo $\pi$.
Use a row change as well to reduce to $B$ having zero row and column
sums over $\mathbb F_3$.

Such matrices are spanned by the rectangles
$(e_i-e_b)(e_j-e_b)^{\mathsf T}$, $1\le i,j<b$, since their top
left $(b-1)$-square entries determine the rest. To obtain each
rectangle multiplied by $\pi$ modulo $\pi^2$, dephase $T$ and
permute to place
$\left(\begin{smallmatrix}1&1\\1&\omega\end{smallmatrix}\right)$
in rows $i,b$ and columns $j,b$. This is possible since every
noninitial dephased row contains every symbol. With $P,R$ the row
and column transpositions, $(I-P)T(I-R)$ is the desired rectangle
times $-\pi$.

We can also correct any residual multiple of $\pi^2$ on a single
site $(i,j)$. Take the same double difference with $P,R$ now
diagonal phase matrices multiplying just row $i$ and column $j$
by $\omega$. This gives $\pi^2 T_{ij}e_ie_j^{\mathsf T}$. The
representation follows.

## 3. Sufficiency and the exact cost of a list

Take any list of length $l$ as in §2 with sum $A$, and a nonempty
list of length $p$ from $\mathcal T$ with sum zero. Both lengths
are multiples of three, by reduction modulo $\pi$. For sufficiently
large $q\equiv2\bmod3$ write $q+1-l=ap+r$ with $0\le r<p$.
Use $a$ copies of the second list and fill the last $r$ places with
triples $T,\omega T,\omega^2T$ from any one $T\in BH(b,3)$.
Thus the $q+1$ direction matrices sum to $A$ and all but boundedly
many belong to $\mathcal T$.

Put $F$ on each diagonal block, $U,V$ on the border, and any
ternary $h$-square $D$ in the corner. Equation (3) of the inverse
theorem gives the Gram block between distinct points. Against the
border it is $FV^*+UD^*$ since $AV^*=0$. With $N=q^2$ this gives
$$
\begin{aligned}
Q(H)={}&\frac{N(q-1)}2\sum_s\|T_s Z^*+ZT_s^*\|_F^2\\
 &+\frac N2\|FF^*+UU^*-(b+h)I_b\|_F^2\\
 &+N\|FV^*+UD^*\|_F^2+\tfrac12\|DD^*-hI_h\|_F^2.
\end{aligned}
$$
The first sum is bounded independently of $q$. This proves the
energy assertion. The logarithm expansion in [the edit bound](core-edits.md)
gives the determinant estimate. The [order-27 example](dense.md)
uses a nonzero $A$ and only six border coordinates.
