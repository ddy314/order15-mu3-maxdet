# All completions of a starting array for odd prime powers

[Brouwer's construction](https://ir.cwi.nl/pub/6553/6553D.pdf#page=4)
gives Barba equality for every odd prime power $q$. We give a
description in terms of the [projective plane construction](plane.md)
that goes in both directions. The initial $q^2+q+1$ blocks below
force a permutation structure on **every** completion. No symmetry
of the completion is assumed.

Put $m=q(q+1)$. Let $F$ be a real conference matrix of order $q+1$,
so $F_{ii}=0$, $F_{ij}=\pm1$ for $i\ne j$ and $FF^T=qI$.
Here is the result, with the initial array specified in Section 1.

**Theorem.** Keeping the points labeled and the initial blocks
fixed, the completions are given by the block matrices of order $m$

$$
V_{ii}=0,\qquad V_{ij}=-F_{ij}P_{ij}\quad (i\ne j),
\qquad VV^T=qI, \tag{1}
$$

where each $P_{ij}$ is a permutation matrix of order $q$.
Two choices give the same completion exactly up to permuting the
$q$ rows within each block row. In particular there is always a
completion, by taking every $P_{ij}=I$.

For $q\ge5$ the construction gives at least
$(1+\lfloor q/2\rfloor)(q!)^q$ distinct completions on the same
labeled points. We do not assert pairwise nonisomorphism.

## 1. Specifying the initial blocks

Take an affine plane of order $q$. Arrange its point by line incidence
matrix $G$ by parallel classes and write $Z=I_{q+1}\otimes\mathbf1_q^T$.
Then $GZ^T=J$ and $G^TG=qI+J-Z^TZ$. In the notation of
[the sparse test](plane.md) put

$$
C=\begin{pmatrix}G\\ Z\end{pmatrix},\qquad
D=\begin{pmatrix}GS\\ FZ\end{pmatrix},\qquad
S=\operatorname{diag}(S_1,\ldots,S_{q+1}).
$$

Here each $S_j$ has order $q$, zero diagonal, signs off the diagonal,
zero line sums and $S_j^T S_j=qI-J$. These ingredients exist for
every odd prime power. Indeed on the field take
$(S_j)_{ab}=\chi(a-b)$ with $\chi$ the quadratic character,
$\chi(0)=0$. For distinct $b,c$, the ratios $(a-b)/(a-c)$ run
over the field except one as $a$ runs over the field except $c$.
Their character sum is $-1$. One may take for $F$ this same matrix
bordered by a row and column of ones and a zero corner.

The projective plane is obtained by adjoining the points at infinity
and their line. Put $h$ equal to the indicator of these points and
$w=\mathbf1-h$. The zero pattern of $D$ is exactly the support of
$C$. Also $D^T w=0$ and

$$
D^TD=q S^TS+qZ^TZ=q^2I.
$$

Thus $[w\ D]$ is the required weighing matrix. The initial blocks
are given by $[h-w\mid C+D\mid C-D]$, and the sparse test uses

$$
R=C^TD=qS+Z^TFZ. \tag{2}
$$

## 2. The shapes forced by a single additional block

Write $b$ for its sparse vector and $a=-Rb/q$.
Let $u=Zb$ record the sums in the classes and put $t=Fu/q$.
Equation (2) gives

$$
a=-Sb-Z^Tt,\qquad u=F^Tt .
$$

Since $a$ is integral, $t$ is integral. The entries of $-t$
are the averages of $a$ on the respective classes.
As $a$ has entries in $\{0,1,-1\}$, $t$ does too. If $t_j\ne0$
then $a$ is constant of absolute value one on that class, where
$b$ must vanish. Also $\sum t_j=-1$ because $\sum a_i=q$.

Let $l$ be the size of the support of $t$. We have $|u_j|\le l$
and $\sum |u_j|\le\sum |b_i|=q$. But

$$
ql=\|F^Tt\|^2=\sum u_j^2\le l\sum |u_j|\le lq .
$$

Thus there is no cancellation within any class of $b$, and the
nonzero $u_j$ have absolute value $l$. Since $l$ is odd, every
index outside the support of $t$ gives an odd, hence nonzero, sum
in $F^Tt$. The other indices give zero. Therefore

$$
l(q+1-l)=q .
$$

There are only two possibilities.

* When $l=1$, $t=-e_i$ for some $i$. The vector $b$ misses class
  $i$ and has exactly one entry $-F_{ij}$ in each class $j\ne i$.
* When $l=q$, $b$ is a constant sign on a single class and is
  zero elsewhere.

The second kind cannot occur in a full orthogonal basis of sparse
vectors. If present on class $j$, every other vector would have
zero sum on that class and would therefore vanish there by the
no-cancellation property. This contradicts spanning since $q>1$.

## 3. How the permutations arise

For a fixed omitted class $i$, two first-kind vectors have the same
sign in each occupied class. Orthogonality forces them to use distinct
positions in every such class. At most $q$ vectors can omit $i$,
so a full basis has exactly $q$ for each $i$. This gives (1).

Conversely, take any (1). Each row $b^T$ has $t=-e_i$ in its
block row. Thus $a=-Sb+Z^Te_i$ consists of ones on the omitted
class and a signed column of $S_j$ on each other class. It has
sum $q$ and vanishes exactly on the support of $b$. Hence $a+b$
and $a-b$ are signs. The [sparse test](plane.md) gives all the new
blocks. Each block recovers $b$ by taking half the difference of
its two sign halves, which also determines the omitted class.
This proves both directions including the equivalence of choices.

## 4. Constructing permutations with nontrivial products

Partition the $q$ labels into pairs and one singleton. For each pair
choose a further conference matrix $F'$ of order $q+1$. Let $P_{ij}$
interchange that pair exactly when $F'_{ij}\ne F_{ij}$, acting
independently on the different pairs. It fixes the singleton.
In the orthonormal sum and difference coordinates of that pair the
corresponding two matrices are $-F$ and $-F'$. The singleton gives
$-F$. Consequently (1) holds.

For $q\ge5$, choose two rows $i,k$ of $F$. On the $q-1$ columns
other than $i,k$, the products $F_{ij}F_{kj}$ are equally often
positive and negative. Choose two columns $j,l$ with equal products
and a third with opposite product. Interchange $l$ and this third
label simultaneously in the rows and columns of $F$ to form $F'$.
This changes the sign of the product around the rectangle
$(i,k)\times(j,l)$. Use this $F'$ for any $s$ of the pairs, and
$F$ itself for the rest. Then

$$
P_{ij}P_{kj}^{-1}P_{kl}P_{il}^{-1}
$$

is a product of exactly $s$ disjoint transpositions.

For counting, replace each $P_{ij}$ by $A_iP_{ij}B_j$ with arbitrary
permutation matrices $A_i,B_j$. This preserves (1) and conjugates
the rectangle product by $A_i$. The cases $0\le s\le\lfloor q/2\rfloor$
therefore give disjoint families, even allowing both sets of
relabelings. In particular some choices cannot be obtained from the
identity blocks by these relabelings.

Within one family vary just the $q+1$ matrices $B_j$. Each fixed
completion arises at most $q!$ times. Indeed if two choices give
the same completion then
$A_iP_{ij}B_j=P_{ij}B'_j$ for all $j\ne i$ with suitable $A_i$.
Fixing one $B'_j$ determines all $A_i$ except possibly $A_j$,
and those already determine all other $B'_k$ by choosing
$i\notin\{j,k\}$. This proves the lower bound.
