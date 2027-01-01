# A dense sequence at the four-block limit

Write $D_3(n)$ for the maximum determinant modulus over
$\mu_3=\{1,\omega,\omega^2\}$ with $\omega=e^{2\pi i/3}$.
Use the [four-block construction](four-block-limit.md).

**Theorem.** For every power $q=3^a\ge27$ and prime power
$v\equiv1\pmod3$ with $v\ge55$, put
$$
                 b=12q^2,\qquad m=bv^2,\qquad n=m+2 .
$$
As $q^2/v\to0$, there are ternary matrices $H$ of order $n$
satisfying, with absolute implied constant,
$$
 \frac{|\det H|^2}{n^n}
    =\frac{1029}{256e^2}\left(1+O(q^2/v)\right).              \tag{1}
$$
Thus the limiting upper ratio is attained along a sequence with
consecutive orders of ratio tending to one. One can take $q=27$
and $v=p^2$ for successive primes $p>3$, by the prime number
theorem. We also give an elementary choice avoiding any
prime-distribution result.

The difficulty in using an affine plane of order $v$ is that
$v+1\equiv2\bmod3$. A sum of that many ternary matrices cannot
be ternary. We arrange for the sum to be the **negative** of a
suitable model. A second matrix, avoiding this model in every
position, corrects the diagonal. A skew-Hermitian identity makes
its Gram interaction vanish on all but a bounded number of
directions.

## 1. Two disjoint matrices at order twelve

Use the group $G=\mathbb F_2^2\times\mathbb F_3$, with the first
factor indexed by $0,1,2,3$ in binary, the second cycling fastest.
A word $w$ defines a developed array by using $w(h-g)$ at
$(g,h)$. Let $T,L$ be the ternary matrices developed from
the following **exponent** words.
$$
   T\longleftrightarrow 100\ 122\ 020\ 002,\qquad
   L\longleftrightarrow 222\ 011\ 101\ 110 .
$$
Here $L$ is exactly the twelve-dimensional model of §2 in the
linked proof. The matrix $T$ is ternary Hadamard. Comparing its exponent word
with any of the eleven nonidentity translates gives four
occurrences of each difference. Also $T$ and $L$ differ in
every position.

We need the following finite identity, proved in §6 below.
There exist seven matrices $S_j^+$ and six matrices $S_j^-$,
all ternary Hadamard of order twelve and all differing
entrywise from $T$, with
$$
                  L=\sum_{j=1}^7 S_j^+-\sum_{j=1}^6 S_j^- .   \tag{2}
$$
We can and do take $S_7^+=\omega T=:S_0$.

## 2. Making the disjoint companion admit a change of sign

Use the affine plane $\mathbb F_q^2$ on coordinates $(x,y)$.
For each direction $s$ let $R_s$ be the same-line matrix,
including its diagonal. We recall the orthogonal decomposition
underlying the construction. Given square matrices $A_s$ of
common size, $\sum_s R_s\otimes A_s$ acts on plane constants
by $q\sum_s A_s$ and on a space of dimension $q-1$ in the plane
factor for each $s$ by $q A_s$. This follows since $R_s/q$
is an orthogonal projection and $R_sR_t=J$ for $s\ne t$.
In particular the array is ternary Hadamard if the $A_s$
and their sum are all ternary Hadamard.

For finite slope $s=\Delta x/\Delta y$ assign
$\rho_s=\omega^{\ell(s)}$ for a nonzero $\mathbb F_3$-linear
functional $\ell:\mathbb F_q\to\mathbb F_3$, and assign
$\rho_\infty=1$. The multiplicities of $1,\omega,\omega^2$
are $q/3+1,q/3,q/3$, so their sum is 1. Set
$$
       R=\sum_s\rho_s R_s,\qquad T'=R\otimes T.
$$
Both are ternary Hadamard. On seven directions of weight 1 use
the seven $S_j^+$. On six directions of each of the other
weights use the six $S_j^-$, once per weight. On all remaining
directions use $S_0$. Call the choices $S_s$ and put
$$
                         L'=\sum_s R_s\otimes\rho_s S_s.
$$
By (2), $\sum_s\rho_s S_s=L$. Thus $L'$ is ternary and
avoids $T'$ at every entry, also on the diagonal blocks.
On the plane constants it acts by $qL$ and elsewhere by
scaled Hadamard matrices. In particular its squared singular
values are
$$
             7b/4,7b/4,7b/4,3b/4,\quad
             b\ (b-6\text{ times}),\quad 0,0 .
$$
This also makes the threshold in (2) of the linked proof
explicit, since $q\ge27$ suffices there. The common left and
right kernel of $L'$ has the two orthogonal
ternary vectors $u'_\pm=\mathbf1_{q^2}\otimes u_\pm$, where
$u_\pm(i,z)=\omega^{\pm z}$ on $G$.

For fixed $y$ and fixed column of $R$, its entry as a function
of $x$ is a third root raised to an affine-linear function
over $\mathbb F_3$. For $y$ equal to the column's second
coordinate it is identically 1, and otherwise use the slope
formula. Partition the rows of $T'$ into triples by taking
cosets of a fixed one-dimensional subspace in the $x$
coordinate and fixing every other index. In each triple every
column is a third-root multiple of a column of the Fourier
matrix $F=(\omega^{ij})_{i,j\in\mathbb F_3}$.

Let $V_{ij}=\omega^{i^2+ij-j^2}$ and $U=VF^*/3$.
Then $U$ is unitary, $UF=V$ and
$$
              (U^*F)_{ij}=-\omega^{-i^2-(j-i)^2}.
$$
Indeed the double sum in $FV^*F$ has exponent
$ix+x^2-xy-y^2+yj$. Completing the two squares gives
$(1+2\omega)^2=-3$ times the displayed phase.
Pair up the row triples arbitrarily. On each pair define
$$
      W_\beta=\begin{pmatrix}0&\beta U\\
                         -\bar\beta U^*&0\end{pmatrix},
               \qquad \beta\in\mu_3,
$$
and use the same notation for the direct sum.
Each $W_\beta$ is skew-Hermitian and unitary. Hence
$P_\beta=W_\beta T'$ are three ternary Hadamard matrices with
$$
        \sum_\beta P_\beta=0,\qquad
        P_\beta T'^*+T'P_\beta^*=0.                           \tag{3}
$$

## 3. Only a bounded number of exceptional directions

There is an absolute bound on the number of ternary Hadamard
matrices needed to sum to $-L'$. Start with $R\otimes S_0$.
At most eighteen of the choices $S_s$ differ from $S_0$.
Each required adjustment
$$
                  R_s\otimes\rho_s(S_s-S_0)
$$
is a difference of two ternary Hadamard matrices. Indeed
use $\rho_s S_s$ or $\rho_s S_0$ in direction $s$ and the
same cancelling triples of matrices in the other $q$
directions. Both sums on the plane constants are Hadamard,
as required by §2. Now negate the entire expression and use
$-A=\omega A+\omega^2 A$. This gives $2+3k\le56$ summands
for $k\le18$ adjustments.

On the affine plane of order $v$, write $E_t$ for the
same-line matrices. Assign the preceding summands to
directions $t$ and fill the remaining directions by triples
from (3). This is possible for $v\ge55$ since
$v+1\equiv2\bmod3$. Write $A_t$ for the assignments. Then
$$
              C=\sum_t E_t\otimes A_t-I_{v^2}\otimes T'
$$
is ternary. Indeed the diagonal blocks are $-L'-T'$, with
each entry the third root missing from the two distinct
letters of $L'$ and $T'$. All off-diagonal blocks are
individual $A_t$.

## 4. The border and determinant

Let $Y$ have columns $\mathbf1_{v^2}\otimes u'_\pm$ and use
any ternary corner $D$ of order two. Set
$$
                 H=\begin{pmatrix}C&Y\\Y^*&D\end{pmatrix}.
$$
On the nonconstant plane spaces the matrix acts by
$v A_t-T'$, repeated $v-1$ times per direction.
The Gram divided by $m$ on each copy differs from $I_b$
by $I_b/v^2$ for ordinary directions by (3), and by a
matrix of operator norm at most $2/v+1/v^2$ on the at most
56 exceptional directions. The total squared Frobenius
error there is $O(b/v)$.

On constants and border, compare $H/\sqrt m$ with
$$
   Z=\begin{pmatrix}-L'/\sqrt b & Y_0\\ Y_0^*&0\end{pmatrix},
              \qquad Y_0=(u'_+,u'_-)/\sqrt b.
$$
The omitted blocks are $-T'/\sqrt m$ and $D/\sqrt m$.
Their operator norms are $O(1/v)$ and their total squared
Frobenius norm is $O(b/v^2)$. As $\|Z\|_{\rm op}$ is
bounded, the Gram comparison here has squared Frobenius
error $O(b/v^2)$.

Thus $HH^*/m=G_0+E$, with $G_0$ the direct sum of $ZZ^*$
and the remaining identity, $\|E\|_F^2=O(b/v)$ and
$\|E\|_{\rm op}=O(1/v)$. The null directions of $L'$ pair
with the border as unitary exchanges in $Z$. Hence $G_0$
has three eigenvalues $7/4$, one $3/4$ and the rest 1.
In particular
$$
 \operatorname{tr}E=n^2/m-(n+2)=4/m,\qquad
 \operatorname{tr}(G_0^{-1}E)=O(1/v)
$$
since $G_0^{-1}-I$ has bounded norm and rank four.
Expand the logarithm of the determinant at the identity
after conjugating by $G_0^{-1/2}$. We obtain
$$
 \log\det(HH^*/m)=\log(1029/256)+O(b/v).
$$
Multiplication by $(m/n)^n=e^{-2}(1+O(1/n))$ proves (1).

## 5. Short intervals and elementary density

With $q=27$ fixed, take $y=\sqrt{(x-2)/(12q^2)}$.
There is a prime $v\equiv1\bmod3$ in
$[y,y+O(y^{21/40})]$. Apply the
[prime argument for the other progression](dense.md) with
$3(u+i\,k!)+1$ in place of $3(u+i\,k!)+2$. The forms are
still admissible since the common residue at the prime three
is now one and the other admissibility checks are unchanged.
This uses [Alweiss and Luo, Theorem 1.1](https://arxiv.org/pdf/1707.05437#page=4).
It gives, for every sufficiently large $x$,
$$
 x\le n\le x+O(x^{61/80}),\qquad
 \frac{|\det H|}{n^{n/2}}=\frac{\sqrt{1029}}{16e}
                               +O(x^{-1/2}).
$$

Here is a way to obtain vanishing relative gaps without
using any prime estimates.

Take $q=3^a$, $v=4^d$, $a\ge3$, $q^2\le\sqrt v$.
Then $q^2/v\to0$ as these orders increase. For an elementary
density argument put $z=\log_4\sqrt{(x-2)/12}$. Choose
$a$ from $3\le a\le\sqrt z$ so that the fractional part of
$z-a\log_4 3$ is as small as possible, and put
$d=\lfloor z-a\log_4 3\rfloor$. The fractional part tends
to zero because the step is irrational. Indeed pigeonholing
gives a fixed positive multiple whose distance to the
nearest integer is less than any prescribed $\epsilon$ and
nonzero. Finitely many successive multiples of that step
give an $\epsilon$-net in the circle. Thus $d\sim z$,
the size restriction holds eventually, and we obtain
$n\le x$ with $n/x\to1$. This proves the consecutive-ratio
assertion for the increasing list of these orders.

## 6. A certificate for (2)

For a binary mask $A$ on $G\times G$ use the ternary matrix
$$
                 S(A)_{gh}=T_{gh}\,\omega^{1+A_{gh}} .
$$
Every such matrix avoids $T$, and $S(A)$ is affine in
$A$ on binary inputs. Namely
$S(A)=\omega T+(\omega^2-\omega)(T\circ A)$ where $\circ$
is entrywise multiplication. The target is $L=S(M)$ with
$M$ developed from $011111000000$.

The following table gives six masks. Each line lists the
four rows of the mask at indices $(i,0)$, in order
$i=0,1,2,3$. Other rows are obtained by simultaneous
translation in the second coordinate of both indices.
For each mask use all its **distinct** translates under
simultaneous translations in the first coordinate of
both indices. The final two columns give the number of
these translates and the first row of their ordinary sum.

| Sign | Four binary rows | Count | Sum |
|:---:|:---|---:|:---|
| $+$ | 001110000000 110001000000 111111010101 111111101010 | 2 | 011211111111 |
| $+$ | 010101101011 101100011011 101011010101 011011101100 | 2 | 110202112022 |
| $+$ | 111011111110 110111101111 111110111011 101111110111 | 2 | 222121222211 |
| $-$ | 000000011011 000000011011 110011010101 011110101010 | 2 | 010101121022 |
| $-$ | 101100101100 100101100101 101100101100 100101100101 | 1 | 101100101100 |
| $-$ | 010000101000 111100111011 101000010000 111011111100 | 2 | 110111112111 |

For explicit verification that each $S(A)$ is Hadamard,
write $e(i,x)$ for the exponent word of $T$, indexed by
$G$. For the four words in each line compute
$$
 w_i(j,y)=e(i\mathbin{\mathrm{xor}}j,y)+1+A_{(i,0),(j,y)}
                         \pmod3 .
$$
For each of the six lines, the three difference counts
$$
 \left(\sum_{j=0}^3\sum_{y=0}^2
    [w_i(j,y)-w_k(j,y-z)=r\bmod3]\right)_{r=0,1,2}
$$
are $(4,4,4)$ for $i=k$, $z=1$, and for $i<k$,
$z=0,1,2$, by substitution. For $i=k$, $z=2$ reverse the
comparison. These are all row comparisons up to translation
and reversal. Translating a mask also translates $S(A)$ as
$T$ is developed.

Finally add the zero mask on the plus side and the all-ones
mask on the minus side. Their matrices are $\omega T$ and
$\omega^2 T$. We have seven plus and six minus masks. Each
orbit sum is developed and adding the signed final column
and subtracting the all-ones word gives $011111000000$.
Thus the signed sum of masks is $M$ and the signed sum of
their coefficients is one. Affinity proves (2).
