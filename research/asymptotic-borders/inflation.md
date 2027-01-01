# Ternary Hadamard matrices at all orders after a subpolynomial enlargement

Write $\omega=\exp(2\pi i/3)$ and $\mu_3=\{1,\omega,\omega^2\}$.
A $BH(n,3)$ is an $n$-square matrix over $\mu_3$ with Gram $nI$.

**Theorem.** Every positive integer $m$ admits a $BH(m108^e,3)$
for some nonnegative integer $e$. We can take
$$
 e=O\left(\frac{\log m}{\log\log m}\right)\qquad(m\longrightarrow\infty).
 \tag{1}
$$
More precisely, if $m-1$ is a sum of $t$ numbers of the form
$3^a6^b$, $a,b\ge0$, with repetitions allowed, then **every**
$e\ge9t+12$ works. An empty sum is allowed.

Consequently, for all sufficiently large real $x$ the distances
to ternary Hadamard orders on both sides of $x$ are at most
$$
 \exp\left(O\left(\frac{\log x}{\log\log x}\right)\right)=x^{o(1)}.
 \tag{2}
$$
In fact a single spacing of this size gives a full arithmetic
progression of such orders throughout $[x/2,2x]$.

The [determinant application](all-orders.md) uses orders from
below. The [unitary application](flat.md) uses orders from above.
The [joint construction](chains.md) uses a matrix in place of
one scalar variable below. It controls determinant and singular
values on a single realization. No hypothesis on primes in short
intervals is needed.

## 1. The idea

For real Hadamard matrices, [Mark](https://aixiv.online/pdf/2611.00465)
combines sparse representations in two bases with a construction
from complementary sequences. See also the use of disjoint
circulants in [Ghaderpour, Theorem 5](https://arxiv.org/pdf/1502.07668#page=10).
In the ternary setting a minus sign takes every letter out of
the alphabet. There is another constraint. Conjugating a Fourier
polynomial reverses its support.

We address both constraints. At each tensor position we use two
different splittings into halves. One produces the anticommutation
needed to cancel mixed terms. The other selects a coefficient or
the conjugate of its reflection. A change of basis at order 108
makes every surviving block ternary. On the sequence side, a
three-element coordinate keeps the two reflected intervals in
different Fourier modes, making their contributions add in
squared norm.

## 2. A local matrix for a complex variable

We need the [order-18 identity](sign.md), Sections 1 and 2.
It gives two $BH(18,3)$ matrices $T,F$ and a skew-Hermitian
unitary $W$ with
$$
 WT=F,\qquad WF=-T,\qquad WE_+=E_-W ,
$$
where $E_+,E_-$ project onto the first and last nine coordinates.
Let $H_6$ be the ternary Hadamard matrix of order six displayed
in that proof. Define a matrix $S$ with six block rows and
columns by
$$
 S_{ij}=(H_6)_{ij}
 \begin{cases}
 T & i\le3,\\
 F & i>3 .
 \end{cases}
$$
Thus $SS^*=108I$ by factoring out the six row matrices.
Write $d=108$ and let $Z$ exchange the first three block rows
with the last three. Define
$$
 D=\operatorname{diag}(W,W,W,-W,-W,-W),\qquad E=I_6\otimes E_+ .
$$
Then $S,ZS,DS$ are all $BH(d,3)$. In particular the minus signs
in $DS$ are absorbed by $-WF=T$. Also
$$
 Z^*=Z,\quad Z^2=I,\quad ZD=-DZ,\qquad
 ZE=EZ,\quad DE=(I-E)D,\quad D^*=-D,\quad D^2=-I .
$$
For any complex $z$ put
$$
 D(z)=(zE+\bar z(I-E))D .
$$
This is skew-Hermitian, $D(z)^2=-|z|^2 I$, and $ZD(z)=-D(z)Z$.
The commutation with $E$ and anticommutation with $D$ are both
needed here.

## 3. A construction on a finite abelian group

Suppose the functions $p_1,\ldots,p_k$ on a finite abelian group
$G$ take values in $\{0\}\cup\mu_3$ and have the following properties.

* Their supports partition $G$. Each support is closed under negation.
* For every character $\chi$ of $G$,
  $$
   \sum_{i=1}^k |\widehat p_i(\chi)|^2=|G|,\qquad
   \widehat p_i(\chi)=\sum_{s\in G}p_i(s)\overline{\chi(s)} .
   \tag{3}
  $$

Then there is a $BH(|G|d^k,3)$. For $s\in G$ form
$$
 \begin{aligned}
 A_i(s)&=(p_i(s) E+\overline{p_i(-s)}(I-E))D,\\
 B(s)&=\sum_{i=1}^k
 Z^{\otimes(i-1)}\otimes A_i(s)\otimes I_d^{\otimes(k-i)} .
 \end{aligned}
$$
At each $s$ exactly one summand is nonzero. In that summand the
two coefficients in $A_i(s)$ are both third roots. Hence all
entries of $B(s)S^{\otimes k}$ are third roots. The preceding
factors are $ZS$, the active factor consists of row multiples
of $DS$, and the remaining factors are $S$.

At a character $\chi$, the Fourier transform of $A_i$ is
$D(\widehat p_i(\chi))$. Thus $\widehat B(\chi)$ is a sum of
skew-Hermitian matrices which anticommute in pairs. For $i<j$
the only sign change in exchanging the two products occurs at
position $i$, between $D(\widehat p_i(\chi))$ and $Z$. Squaring
and using (3) gives
$$
 \widehat B(\chi)\widehat B(\chi)^*
 =-\widehat B(\chi)^2=|G|I .
$$
Now use the block matrix indexed by $x,y\in G$ whose $(x,y)$
block is $B(x-y)S^{\otimes k}$. On vectors
$(\chi(y)v)_{y\in G}$ it acts by the matrix
$\widehat B(\chi)S^{\otimes k}$ on $v$. Consequently its Gram is
$|G|d^k I$, as claimed.

## 4. Six sequences of length $3^a6^b$

For $L=3^a6^b$ there are six polynomials $f_i(z)$ with a third
root at every degree $0,\ldots,L-1$, no other terms, and
$$
 \sum_{i=1}^6 |f_i(z)|^2=6L\qquad (|z|=1). \tag{4}
$$
Here is a direct delay construction. For background on this
approach to complementary sequences see
[Wang et al.](https://arxiv.org/abs/2001.04898).

Suppose we have $r$ polynomials of length $l$ with sum of squared
moduli $rl$ on the circle, where $r$ is three or six. Multiply the
$j$-th by $z^{jl}$, indexing from $j=0$, and apply the first $r$
columns of a ternary Hadamard matrix of order $s\ge r$.
The $s$ output polynomials have length $rl$, since the shifted
intervals partition $[0,rl-1]$. They have ternary coefficients
and sum of squared moduli $srl$ by column orthogonality.

When $a>0$ start with three constants one, use $a-1$ steps with
$r=s=3$ and the Fourier matrix of order three, then one step
with $r=3,s=6$ using $H_6$. When $a=0$ just start with six
constants one. In both cases finish with $b$ steps using $H_6$
with $r=s=6$. This proves (4).

## 5. Making the supports disjoint and symmetric

Take a representation $m-1=\sum_{\ell=1}^t L_\ell$ as in the
theorem. Use the group
$$
 G=\mathbb Z_{18m}\times\mathbb Z_3 .
$$
Its first coordinate has fixed points $0,9m$ under negation.
In the positive half $1,\ldots,9m-1$ put, for each $L=L_\ell$,
nine consecutive disjoint intervals of length $L$. This leaves
exactly eight individual positions. Each interval or individual
position is used together with its negative.

For one length $L$, index its nine intervals by $j=0,1,2$
and $i=1,2,3$. Denote the corresponding interval by $I$.
Define one function for each $(j,i)$, as follows.

* On $I$ write the coefficients of $f_i$ in increasing order,
  multiplying them by $\omega^{jc}$ in the second coordinate $c$.
* On $-I$ write the coefficients of $f_{i+3}$ in increasing order
  of the ordinary representatives in $[0,18m-1]$, multiplying them by
  $\omega^{(j+1)c}$.
* Set the function to zero elsewhere.

For a character with frequency $h\bmod3$ on the second coordinate,
the sum over $c$ is either zero or three. The interval $I$
contributes only at $h=j$, the reflected interval only at
$h=j+1$. Thus the two terms never interact. Every frequency
receives the first three sequences from the positive intervals
with $j=h$ and the last three from the negative intervals with
$j=h-1$. The first coordinate transform evaluates the six
polynomials at a common point of the unit circle, up to phases
from the interval starts. Hence by (4) these nine functions
contribute $9\cdot 6L=54L$ to (3) at every character.

Each remaining pair $\{u,-u\}$ receives one function supported
there times $\mathbb Z_3$. Use $\omega^{jc}$ and $\omega^{j'c}$
at the two positions, assigning $(j,j')=(0,1)$ three times,
$(1,2)$ three times and $(2,0)$ twice. At $0$ and $9m$ put
two separate functions with respective frequencies zero and two.
Each frequency now occurs six times among these last
$2\cdot8+2$ positions, with no repetition within a pair.
Their contribution is $6\cdot9=54$ at every character.

The supports partition $G$ and are individually symmetric.
The total in (3) is $54(m-1)+54=|G|$. There are $k=9t+10$
functions. Section 3 gives an order $54m108^{9t+10}$.
Tensor with three copies of $H_6$. Since $54\cdot6^3=108^2$,
the order becomes $m108^{9t+12}$. Further tensoring with $S$
permits every larger exponent.

## 6. Choosing the scale uniformly

The bases $3,6$ are multiplicatively independent by the valuations
at two and three. By [Krenn, Suppakitpaisarn and Wagner, Lemma 3](https://arxiv.org/pdf/1808.06330#page=4)
there are absolute constants $C,\kappa>0$ such that every integer
$r>1$ admits a product $B=3^a6^b$ with
$$
 r\exp(-C(\log r)^{-\kappa})\le B\le r.
$$
Subtract $B$ and iterate on the remainder, using one for the last
unit if necessary. Starting at $r=m-1$, while the remainder is at
least $\sqrt m$ each step reduces it by a factor of at least
$(\log m)^{\kappa/2}$ for large $m$. This takes
$O(\log m/\log\log m)$ steps. Repeat with the square root as the
new scale. Down to the scale $\exp(\sqrt{\log m})$ the logarithms
of the scales halve and the denominators are at least
$\tfrac12\log\log m$. Ordinary base-three expansion, splitting
a digit two into two summands, finishes with $O(\sqrt{\log m})$
more terms. This proves (1).

For the weaker $e=o(\log m)$ used in the subpolynomial conclusions,
an elementary argument suffices. Given $\epsilon>0$, the fractional
parts of $b\log_3 6$ for a sufficiently long fixed initial segment
of the nonnegative integers have circular gaps below $\epsilon$.
Indeed the step is irrational. By pigeonholing, a positive multiple
has distance strictly between zero and $\epsilon$ from an integer,
and successive multiples of that step give the required finite net.
For every sufficiently large $r$ take the preceding fractional part
at $\log_3 r$ and choose $a$ to give
$r3^{-\epsilon}\le 3^a6^b\le r$. Since $b$ is bounded, $a\ge0$.
The remainder shrinks by a factor at most $1-3^{-\epsilon}$,
which can be made arbitrarily small. Finishing the bounded tail
by ones proves the claim.

Finally take $e_x$ to be the largest of the sufficient exponents
$9t+12$ chosen above for $1\le m\le 3x$. By (1) the spacing
$L_x=108^{e_x}$ has the size asserted in (2). Every positive
multiple $mL_x$ up to $3x$ is a ternary Hadamard order by
padding to this common exponent. In particular use
$\lfloor x/L_x\rfloor$ and $\lceil x/L_x\rceil$ as multipliers,
or their neighbours when equality holds. This proves (2).
