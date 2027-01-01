# A six-row border from one character of order four

Let $G$ be abelian of order $m$, $n=2m+6$ and $x,y:G\to\mu_6$.
Use the [two-circulant core](README.md)

$$
M=\begin{pmatrix}X&Y\\Y^*&-X^*\end{pmatrix},\qquad
X_{g,h}=x(h-g),\quad Y_{g,h}=y(h-g).
$$

Write $z=e^{\pi i/3}$, $E=\mathbb Z[z]$, $\tau=2z-1=i\sqrt3$,
$\widehat x(\psi)=\sum_g x(g)\psi(g)$ and
$S(\psi)=|\widehat x(\psi)|^2+|\widehat y(\psi)|^2$.

**Theorem.** Suppose $m>24$ and $3\nmid m$. The core $M$ occurs in
a $BH(n,6)$ with six rows and six columns added if and only if
there are a real character $\eta$ and a character $\chi$ of order
four with

$$
S(\psi)=
\begin{cases}
6 & \psi\in\{\eta\chi,\eta\chi^2,\eta\chi^3\},\\
n & \text{otherwise},
\end{cases}
\qquad |\widehat x(\eta\chi)|^2\ne3. \tag{1}
$$

Sufficiency holds without the restrictions on $m$. No form of the
border is assumed in the converse. At order 134 this gives a
construction problem on **64** points. It uses no cubic character.
At the end we construct matrices of orders 22 and 38 by hand.

One can use the criterion entirely in the original group. Multiply
both words by $\eta$ to remove the twist and put $K=\ker\chi$.
With $C_x(t)=\sum_g\overline{x(g)}x(g+t)$ the spectrum in (1) says

$$
C_x(t)+C_y(t)=n\,{\bf1}_{t=0}+2-8\,{\bf1}_{t\in K}.
\tag{2}
$$

Indeed the sum of the three nontrivial characters of $G/K$ is
$4{\bf1}_K-1$. The remaining test in (1) uses only the four sums of
$x$ over the cosets of $K$.

## 1. Why a quotient of order four appears

On each pair of character lines $M$ acts by
$\left(\begin{smallmatrix}a&b\\\bar b&-\bar a\end{smallmatrix}\right)$
with $a=\widehat x(\psi)$, $b=\widehat y(\psi)$.
Both Gram matrices act there by $S(\psi)I_2$.

Suppose $H=\left(\begin{smallmatrix}-W^*&U^*\\ V&M\end{smallmatrix}\right)$
is a completion. Then

$$
UU^*=VV^*=nI-MM^*,\qquad VW=MU.
$$

The first matrix has rank at most six and trace $12m$.
At most three characters have $S(\psi)<n$. Two could account for
at most $4n<12m$, so there are three, forming a set $D$, and
$\sum_{\psi\in D}S(\psi)=18$.

Since the Gram matrix has entries in $E$, $D$ is closed under
the Galois group of the $m$th roots of unity over $\mathbb Q(z)$.
For $3\nmid m$ all powers prime to $m$ occur, by the Chinese
remainder theorem applied to the cyclotomic field of order $3m$.
A character of order $d$ therefore has orbit size $\varphi(d)$.
The only orders dividing $m$ with $\varphi(d)\le3$ are $1,2,4$.

Thus $D$ consists of three real characters or one real character
and an inverse pair of order four. In either case, multiplication
by a real character makes $D$ the three nonidentity characters
of a subgroup of order four. For three real characters use their
product. For $\{\rho,\alpha,\alpha^{-1}\}$ use $\rho\alpha^2$.
Twisting both words by this real character amounts to sign changes
on rows and columns of the core.

After this twist, compare $VV^*$ with $2mP$, where $P$ projects
onto the two copies of the three exceptional lines. The entries of
$2mP$ are integers by character orthogonality on the quotient of
order four. Within either copy each entry of the difference has
modulus at most

$$
\frac1m\sum_{\psi\in D}|6-S(\psi)|\le\frac{24}m<1
$$

since the three energies are nonnegative and sum to 18. Cross entries
vanish. Every nonzero element of $E$ has modulus at least one, so
$VV^*=UU^*=2mP$. In particular all three energies are six and
$V^*V=U^*U=2mI_6$.

### A constraint from reduction modulo three

For a real exceptional character the two individual norms must be
$3,3$. Indeed the Eisenstein norms at most six are $0,1,3,4$.
Both coefficients are therefore multiples of $\tau$.

If all three characters are real, $MU$ vanishes modulo $\tau$.
To see this, expand the columns of $U$ in the exceptional characters.
The only denominator is $m$, invertible modulo $\tau$.
Now $W=V^*MU/(2m)$ would vanish modulo $\tau$, impossible for a
matrix of units. This rules out the elementary abelian quotient.

In the cyclic case write $D=\{\chi,\chi^2,\chi^3\}$, and for either
word $f$ write

$$
\widehat f(\chi)=u+iv,\qquad
\widehat f(\chi^3)=u-iv,\qquad \widehat f(\chi^2)=r,
$$

where $u,v\in E$ are the differences of the sums on opposite cosets
in the order $1,i,-1,-i$. Thus $u+v\equiv r\bmod 2$.
If $|\widehat x(\chi)|^2=3$ then also $|\widehat y(\chi)|^2=3$.
Since $|u+iv|^2=N(u)+N(v)+2\operatorname{Im}(u\bar v)$ and the
last term belongs to $\sqrt3\,\mathbb Z$, this forces
$N(u)+N(v)=3$ for each word. One component is zero and the other
a multiple of $\tau$. The same vanishing argument applies in
$E[i]$ modulo $\tau$, since all exceptional coefficients are
multiples of $\tau$ and the character values belong to $E[i]$.
This proves necessity.

## 2. The three small matrices needed for construction

Assume (1) and remove $\eta$ as above. The following normalizations
preserve the possibility of bordering the **given** core. We may
translate and scale the words independently. In fact, for commuting
phase times translation matrices $A,B$, the replacement
$(X,Y)\mapsto(XA,YB)$ is realized by multiplying $M$ on the left by
$\operatorname{diag}(I,(AB)^*)$ and on the right by
$\operatorname{diag}(A,B)$. We may also swap the words by swapping
the two block columns and negating the lower block row. We may use
$\chi^{-1}$ as generator.

In the notation above, all possibilities reduce to the following
table, with $a,b\in\{1,-1\}$. Only the quotient sums enter the table.

| Case | $(u_x,v_x,r_x)$ | $(u_y,v_y,r_y)$ |
|---|---|---|
| A | $(1,0,a\tau)$ | $(1,2,b\tau)$ |
| B | $(1,z,a\tau z^2)$ | $(1,2-z,b\tau z^2)$ |
| C | $(1,z,a\tau z^2)$ | $(1,-1-z,b\tau z)$ |

**Derivation.** The two positive integers $N(u)+N(v)$ sum to six
by averaging the energies at $\chi,\chi^3$. Positivity follows
from $u+v\equiv r\bmod2$ and $N(r)=3$. The split $3+3$ would
violate (1).

For $1+5$ the first word has one unit and a zero. The second
has a unit and twice a unit, with zero imaginary cross term.
A translation can rotate $(u,v)$ to $(-v,u)$. Thus independent
rotations, phases and choice of generator give case A.

For $2+4$ the first word has two units. They cannot be parallel
because $u+v$ is nonzero modulo two. Choosing the generator to
make $\operatorname{Im}(\bar u v)>0$, a rotation and scaling
give $(1,z)$. Indeed a quarter turn changes the ratio $v/u$ to
$-u/v$, interchanging $z,z^2$. The other word must cancel the
imaginary cross term. Its two component norms are therefore
$1,3$ in some order. With the unit first and scaled to one, the
other component has imaginary part $-\sqrt3/2$ and norm three,
giving $2-z$ or $-1-z$. In every case $r$ is $\tau$ times a unit.
Its residue $u+v$ modulo two determines it up to sign, since
$E/2E=\mathbb F_4$ and opposite units are the only identifications.

## 3. A border independent of the size of the group

On the quotient of order four let $T(u,v,r)$ be the circulant,
in the same convention as $X$, with first row

$$
\frac14(r+2u,\ -r+2v,\ r-2u,\ -r-2v).
$$

This is Fourier inversion with the trivial coefficient set to zero.
Form $M_4$ as for $M$ using $T_x,T_y$. On the exceptional subspace
it represents $M$ exactly. We give $8\times6$ matrices $U_0,V_0$.
Lift each four-row half by repeating its rows on the cosets of
$\ker\chi$ to obtain $U,V$.

Each line below lists the **six columns** of one matrix.
Each digit $j$ represents $z^j$. In particular the two four-entry
halves of each column have sum zero.

```
D   00330033 00333300 03030330 03033003 03300303 03303030
E   00330033 00333300 03140341 03253025 03410314 03523052
F   00330033 00333300 03032552 03035225 03302525 03305252
G   00330033 00333300 03031441 03034114 03301414 03304141
J   00330033 00333300 03143014 03250352 03413041 03520325
L   00330033 00333300 03144103 03252530 03411403 03525230
```

| Case | $U_0$ | $V_0$ if $a=b$ | $V_0$ if $a\ne b$ |
|---|---|---|---|
| A | D | D | D |
| B | E | F | G |
| C | G | J | L |

The inner products of the printed columns give
$U_0^*U_0=V_0^*V_0=8I_6$. Hence $UU^*=VV^*=2mP$.
Put

$$
W=\frac{V^*MU}{2m}=\frac{V_0^*M_4U_0}{8}.
$$

For a short check of the alphabet, here are the products in the
last expression, this time with the six **rows** written in order.
They use only $z^2=z-1$. For example the first column of both small
bases has the same two halves $(1,1,-1,-1)^T$. The first diagonal
entry of $W$ is $(u_x+u_y+\bar u_y-\bar u_x)/2=1$.

```
A ++  003000 033033 332115 001224 035415 031251
A +-  003000 033033 332151 001242 031215 035451
A -+  003000 033033 334515 005424 035451 031215
A --  003000 033033 334551 005442 031251 035415
B ++  003015 033345 213543 544032 021051 025413
B +-  003015 033345 324414 055323 025053 021411
B -+  003015 033345 322050 051141 021411 025053
B --  003015 033345 211305 540210 025413 021051
C ++  002533 031455 222331 413415 300540 004351
C +-  002533 031455 222313 413451 300504 004315
C -+  002533 031455 220531 411015 302340 000151
C --  002533 031455 220513 411051 302304 000115
```

Now $VW=PMU=MU$ and $W^*W=U^*M^*PMU/(2m)=6I_6$.
Since $MM^*=nI-2mP$, the matrix
$\left(\begin{smallmatrix}-W^*&U^*\\V&M\end{smallmatrix}\right)$
has Gram $nI$. Undoing the monomial normalizations gives a border
of the original core.

## 4. Two examples

Use $G=C_4\times\mathbb F_2^d$ and $\chi(t,h)=i^t$.
Each word lists the four slices in order, using binary order
inside each slice.

| $n$ | $d$ | $x$ | $y$ | Case and signs |
|---:|---:|---|---|---|
| 22 | 1 | `13 42 32 42` | `02 15 13 42` | A $++$ |
| 38 | 2 | `1253 1324 0233 4224` | `1145 1535 2451 5313` | B $--$ |

For verification at a binary frequency $j$, take the four sums
$c_t=\sum_h(-1)^{j\cdot h}f(t,h)$ for each word. Set $u=c_0-c_2$,
$v=c_1-c_3$. The entries below are the tuples

$$
\left(N\left(\sum c_t\right),\
N\left(\sum(-1)^t c_t\right),\
N(u)+N(v),\ \frac{2\operatorname{Im}(u\bar v)}{\sqrt3}\right).
$$

| $n$ | $j$ | $x$ | $y$ |
|---:|---:|---|---|
| 22 | 0 | $(19,3,1,0)$ | $(3,3,5,0)$ |
| 22 | 1 | $(13,13,7,0)$ | $(9,9,15,0)$ |
| 38 | 00 | $(37,3,2,-1)$ | $(1,3,4,1)$ |
| 38 | 01 | $(31,25,10,-3)$ | $(7,13,28,3)$ |
| 38 | 10 | $(31,13,8,3)$ | $(7,25,30,-3)$ |
| 38 | 11 | $(25,19,16,9)$ | $(13,19,22,-9)$ |

The two order-four energies are the third entry plus or minus
$\sqrt3$ times the last. Adding the tuples verifies (1). The examples
illustrate the two distinct splits $1+5$ and $2+4$. They do not
supply the length-64 pair needed at order 134.
