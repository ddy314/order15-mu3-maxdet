# The optimal order of the deficit when equality is impossible

Let $D_3(n)$ be the largest absolute determinant of an $n$-square
matrix over $\mu_3=\{1,\omega,\omega^2\}$, $\omega=e^{2\pi i/3}$.
Put $\Delta_n=1-D_3(n)/n^{n/2}$ and
$Q(H)=\|HH^*-nI\|_F^2/2$.

**Theorem.** At the odd orders
$$
 q=3^a,\qquad n=27q+18,\qquad a=1,2,\ldots
$$
the Hadamard bound is impossible, yet
$$
 \min_H Q(H)=\Theta(n),\qquad \Delta_n=\Theta(1/n).
 \tag{1}
$$
The basic construction below has $Q(H)=567(n-18)$ and
$$
 \frac{|\det H|}{n^{n/2}}=1-\frac{567}{2n}+O(n^{-2}).
$$
The [rotated border](border-rotation.md) improves this to
$Q(H)=189n-2430$ and ratio $1-189/(2n)+O(n^{-2})$ without
changing the orders. Optimality here is in
the order of magnitude. The [projection lower bound](optimal-power.md)
gives $Q(H)\ge n/2$ and $\Delta_n=\Omega(1/n)$ at every
obstructed order. In particular
$$
 0<\liminf_{\substack{n\to\infty\\BH(n,3)\ \mathrm{absent}}}
       n\Delta_n<\infty ,
$$
also on restricting to odd multiples of three.

Moreover, for an absolute $\kappa>0$ and every sufficiently large
$x$, some obstructed odd order $n$ in
$[x,x+O(x/(\log x)^\kappa)]$ satisfies (1) with absolute constants.
These examples all have more than one factor of three. The optimal
rate within $15\bmod18$ remains open here.

## 1. What the direct sum needs

We want singular values whose squares stay within a constant of
$n$, except for a bounded number of errors of size $O(\sqrt n)$.
Use three copies of a ternary Hadamard matrix $A$ of order $m$
and three copies of a sparse matrix $W$ of order $2(m+d)$ with
$$
 WW^*=(m+d)I .
$$
Here $d$ will be fixed. After multiplication by three the two
squared singular values are $9m$ and $9(m+d)$, on opposite sides
of $n=9m+6d$. The task is to turn this direct sum into a ternary
matrix.

Use a common index set of $m$ ordinary labels and $d$ extra
labels for each half of $W$. Index the two halves by
$\epsilon,\eta\in\{1,-1\}$ and the labels by $x,y$. We ask for
three properties.

* Every entry of $W$ is zero or a third root. At fixed $x,y$ the
  two-by-two support in $\epsilon,\eta$ is a permutation matrix.
* Between ordinary and extra labels, in either direction, that
  permutation exchanges the two halves.
* On the extra labels the matrix is $I_2\otimes S$ with
  $S\in BH(d,3)$.

The first condition ensures a single contribution per entry in
the large square. The second does the same at the two borders.
Only the small corner then needs to be changed.

## 2. A weighing matrix with complementary supports

For (1) set $d=3$, $m=3q$, and
$$
 S=(\omega^{uv})_{u,v\in\mathbb F_3},\qquad
 B=\operatorname{diag}(\omega^{-u^2}) S,\qquad
 \delta=\omega-\omega^2 .
$$
Use the delay matrix $\Lambda(z)=\operatorname{diag}(1,z,z^2)$.
Form the matrix polynomial
$$
 P(z)=\delta^{-1} B\Lambda(z^{3^{a-1}})S
       \Lambda(z^{3^{a-2}})S\cdots S\Lambda(z)B^*
     =\sum_{l=0}^{q-1}P_l z^l .
$$
There are $a$ delays with $a-1$ copies of $S$ between them.
For $a=1$ this means $\delta^{-1}B\Lambda(z)B^*$. Then
$$
 P(z)P(z)^*=qI\quad (|z|=1),\qquad
 P_l S,\ -P_l^*S\ \text{are ternary}. \tag{2}
$$
Indeed the first identity follows by multiplying normalized
unitaries. For the second, the ternary digits of $l$ fix one
index at every delay. Thus $P_l$ is $\delta^{-1}$ times a third
root times the outer product of two columns of $B$.
Completing the square gives
$(B^*S)_{uv}=\delta\,\omega^{-(v-u)^2}$, and
$\bar\delta=-\delta$. This is why we use the same endpoint
matrix twice.

On $q+1$ sites, each with $d$ coordinates, let $K$ be the block
circulant with symbol $zP(z)$, that is, put $P_l$ at every
site difference $l+1$ modulo $q+1$. There is a zero block on
the diagonal. By (2), $KK^*=K^*K=qI$, by evaluating the symbol
at all $(q+1)$-st roots of unity. Put
$$
 W=\begin{pmatrix}I&K\\-K^*&I\end{pmatrix}
        (I_{2(q+1)}\otimes S). \tag{3}
$$
Now $WW^*=d(q+1)I$. Between distinct sites precisely the two
off-diagonal blocks are ternary, and at equal sites precisely
the two diagonal blocks are ternary. Designate one site as extra.
This proves all three properties of Section 1. An $A\in BH(m,3)$
is supplied by the ordinary Fourier tensor powers.

## 3. The change of basis

Start with three copies $A_i$ of $A$ and three copies $W_i$ of
$W$, indexed by $i\in\mathbb F_3$. Regard the signs $1,-1$ as
the two nonzero field elements. Order the coordinates of their
direct sum in triples, as follows. In a triple $(i,x;s)$ the
coordinate after the semicolon runs over the field.

* Ordinary row triple $(i,x;s)$. Use the row $x$ of $A_i$ at
  $s=0$ and the rows $(s,x)$ of $W_i$ at $s=\pm1$.
* Ordinary column triple $(j,y;t)$. At $t=j$ use column $y$ of
  $A_j$. At $t\ne j$ use column $(j-t,y)$ of $W_t$.
* Extra row triple $(\epsilon,x;s)$. Use the row $(\epsilon,x)$
  of $W_s$ at position $s$. Extra column triples $(\eta,y;t)$
  similarly use column $(\eta,y)$ of $W_t$.

Ordinary and extra labels are disjoint. These rules use every
coordinate once. In particular the ordinary column $(\eta,y)$
of $W_i$ occurs at $j=i+\eta$, $t=i$.

Multiply the reordered direct sum by three. Within each triple
multiply on the left by the unitary three-point Fourier matrix
$F$ and on the right by $F^*$. Call the result $H_0$.
Before this operation every three-by-three cell outside the
extra-to-extra corner has exactly one nonzero entry.

* Between ordinary triples with $i=j$, the entry is from $A_i$.
  For $i\ne j$ it comes from column $(j-i,y)$ of $W_i$, in
  exactly one of the two row halves by complementary support.
* From an ordinary row triple to an extra column triple only
  $W_i$ contributes, at row sign $-\eta$.
* From an extra row triple to an ordinary column triple the
  column sign must be $-\epsilon$, so the unique copy is
  $W_{j+\epsilon}$.

Thus every entry outside the corner is ternary after the
operation, since the two Fourier factors contribute a product
of modulus $1/3$ with ternary phase. Inside the corner the copy
index carries the identity, so the corner becomes
$$
 E=3I_6\otimes S
$$
up to ordering the extra triples, using the sign and transformed
copy index before the label. Replace just this corner by
$T=H_6\otimes S$, where $H_6$ is the
[order-six matrix](sign.md) with diagonal one. This defines the
ternary matrix $H$.

## 4. The exact energy

Write $H_0=\left(\begin{smallmatrix}X&Y\\Z&E\end{smallmatrix}\right)$.
Its row Gram has no cross term between ordinary and extra rows.
On ordinary rows it has eigenvalues $9m$ with multiplicity $3m$
and $9(m+d)$ with multiplicity $6m$. On the extra rows it is
$9(m+d)I$. The column Gram has the same properties. Consequently
$$
 ZZ^*=Y^*Y=9mI.
$$
Replacing $E$ by $T$ leaves the upper Gram block unchanged,
makes the lower block $nI$, and gives cross block $Y(T-E)^*$.
Since $H_6$ has diagonal one,
$$
 \|T-E\|_F^2=(6\cdot4+30)d^2=54d^2 .
$$
It follows that
$$
 Q(H)=\tfrac12\big(3m(6d)^2+6m(3d)^2\big)+9m\cdot54d^2
     =567md^2. \tag{4}
$$

For fixed $d$, let $x_i$ be the eigenvalues of $HH^*/n-I$.
They sum to zero, have squared sum $2Q/n^2=O(1/n)$ and have
maximum absolute value $O(n^{-1/2})$. Their cubed sum is
$O(n^{-2})$. Indeed, for the unnormalized error
$\left(\begin{smallmatrix}U&V\\V^*&0\end{smallmatrix}\right)$
the cubic trace is $\operatorname{tr}U^3+3\operatorname{tr}(UVV^*)$,
which is $O(n)$ since $\|U\|_{\rm op}\le6d$ and
$\|V\|_F^2=O(n)$. Also $\sum x_i^4=O(n^{-2})$.
Taylor expansion now gives
$$
 \log\frac{|\det H|}{n^{n/2}}
 =-\frac{Q(H)}{2n^2}+O(n^{-2})
 =-\frac{63d^2}{2n}+O(n^{-2}). \tag{5}
$$
For $d=3$ this proves the asserted formulas. Finally
$n/9=3q+2$ is odd and congruent to two modulo three.
The [Eisenstein norm obstruction](README.md) proves impossibility
of equality, completing (1).

## 5. Keeping linear energy in short relative intervals

To vary the scale, a second digit size can be inserted without
losing (2). Take an odd $r>1$ admitting a $BH(r,3)$ and having
a prime factor other than three. For instance take $r=21$ by
[Lampio, Östergård and Szöllősi, Theorem 4.8](https://arxiv.org/pdf/1707.02287#page=12),
or use any fixed nontrivial example from
[the odd order construction](odd-orders.md), Section 3.
Set $s=r^2$ and $d=3s$.

First find a unitary $U$ of order $s$ with entries in
$\mu_3/\sqrt s$ and $V\in BH(s,3)$ such that $U^*V$ is ternary.
On the grid $\mathbb Z_r^2$ take three partitions by the first
coordinate, the second coordinate and their sum. On each part
use a normalized ternary Hadamard basis of order $r$ supported
there. Each partition gives a unitary basis matrix $X_i$. Parts
from two different partitions meet in a single point. Hence
$X_i^*X_j$ has entries in $\mu_3/r$ when $i\ne j$. Take
$U=X_1^*X_2$, $V=rX_1^*X_3$.

Write $q=3^a s^b$, $a\ge1$, $b\ge0$. Let $P_3(z)$ be the
polynomial of Section 2 for $3^a$. With
$\Lambda_s(z)=\operatorname{diag}(1,z,\ldots,z^{s-1})$ put
$$
 P_s(z)=\sqrt s\,U\Lambda_s(z^{s^{b-1}})V
       \cdots V\Lambda_s(z)U^*
$$
for $b\ge1$, with $b$ delays and $b-1$ internal copies of $V$.
For $b=0$ use $P_s(z)=I$. Its squared scale is $s^b$ on the
circle. For $b\ge1$ each coefficient is $\sqrt s$ times a third
root times an outer product of two columns of $U$. Thus each
coefficient and its adjoint become ternary on right multiplication
by $V$. The same assertion is immediate for $b=0$.

In (2) and (3) use
$$
 P(z)=P_3(z^{s^b})\otimes P_s(z),\qquad S=S_3\otimes V
$$
with $S_3$ the order-three matrix of Section 2. Each degree
$0,\dots,q-1$ has a unique pair of digit indices. The minus
sign in (2) is absorbed by the order-three factor alone. Tensor
products also supply $A$ at $m=dq$. This proves (4) and (5)
at $n=d(9q+6)$. This order is odd and has an inert prime to odd
valuation, since $3q+2\equiv2\bmod3$ and $d=3r^2$.

The multiplicatively independent bases $3,s$ satisfy the
hypotheses of [Krenn, Suppakitpaisarn and Wagner, Lemma 3](https://arxiv.org/pdf/1808.06330#page=4).
Applied just above $x/(27d)$ it gives a product $3^{a-1}s^b$
between $x/(27d)$ and $(x/(27d))(1+O((\log x)^{-\kappa}))$.
Explicitly, if the lemma gives
$y\exp(-C/(\log y)^\kappa)\le3^{a-1}s^b\le y$, take
$y=\lceil(x/(27d))\exp(3C/(\log x)^\kappa)\rceil$.
This proves the interval assertion.
