# An integral quotient on eight affine planes

We construct the first matrix in the [seven-cycle criterion](seven.md).
In particular the range restriction holds simultaneously with the
row and column equations

$$
0\le T_{xy}\le7,\qquad T\mathbf1=T^T\mathbf1=247\mathbf1,\qquad
TT^T=T^TT=127I+834J. \tag{1}
$$

The construction uses $73=1+8\cdot9$. The constant part takes a
single skew matrix of order eight. The other four parts can be
chosen as orthogonal frames in dimension eight, coupled only by
linear congruences and the interval for the entries.

## 1. Construction rule

Write $T=3J+F$. The new line sum is 28 and the desired Gram
is $127I+9J$. Take a point $\star$ and eight copies of the plane
$V=\mathbb F_3^2$. Use

$$
F_{\star\star}=1,\quad F_{(i,x),\star}=a_i,\quad
F_{\star,(j,y)}=b_j,\quad F_{(i,x),(j,y)}=f_{ij}(y-x)
$$

with each $f_{ij}$ even. The nonzero arguments form four opposite
pairs, represented in order by

$$
(1,0),\quad (0,1),\quad (1,-1),\quad(1,1).
$$

Let $F_0$ be the matrix of values at zero and $F_s$ the matrices
on these four pairs. Put $u=\mathbf1_8$ and define

$$
\begin{aligned}
G&=F_0+2\sum_{s=1}^4 F_s,&
W_s&=F_0+3F_s-\sum_{j=1}^4 F_j,\\
w&=\binom{1}{3u},&
B&=\begin{pmatrix}1&3b^T\\3a&G\end{pmatrix}.
\end{aligned}
$$

The necessary and sufficient equations for the two line sums
and Gram matrices are

$$
Bw=28w,\qquad BB^T=127I_9+9ww^T,\qquad
W_s W_s^T=127I_8\quad(1\le s\le4). \tag{2}
$$

Indeed use the unit indicator of $\star$ and one third of each
plane indicator for the constants on the planes. They give $B$,
with the all-ones vector represented by $w$. Every nontrivial
character of $V$ sums to two on the nonzero pair in its kernel
and to $-1$ on each other pair. The corresponding action is $W_s$
for that kernel. This orthogonal decomposition proves the claim,
since $w^Tw=73$ and $127+9\cdot73=28^2$ give $B^Tw=28w$
and the transpose Gram as well.

## 2. Building the constant part

Take

$$
\begin{aligned}
a&=(-2,-1,0,0,1,1,2,2)^T,\\
v&=(1,-1,0,0,1,1,-1,-1)^T,\qquad R=I-vv^T/3,\\
b&=Ra=(-1,-2,0,0,2,2,1,1)^T .
\end{aligned}
$$

Here $u^Ta=3$, $a^Ta=15$, $v^Tv=6$ and $u^Tv=0$. The map
$R$ is a reflection fixing $u$. To scale the complement of
$u,a$ by the required squared factor, use $127=4^2+111$.
The following skew matrix $K$ has $KK^T=111I$,
$Ku=3u-8a$ and $Ka=15u-3a$, by multiplication.

~~~
 0  1  3  3 -3  5  7  3
-1  0  3  1  5 -5  1  7
-3 -3  0  1  3  7 -5  3
-3 -1 -1  0  7  1  5 -5
 3 -5 -3 -7  0  1  3  3
-5  5 -7 -1 -1  0  1  3
-7 -1  5 -5 -3 -1  0 -1
-3 -7 -3  5 -3 -3  1  0
~~~

Set

$$
M=4I+K+3uu^T+au^T-ua^T-aa^T/3,\qquad G=MR.
$$

On the perpendicular to $u,a$, $M$ acts by $4I+K$.
Its skew part kills $u,a$, and
$Mu=28u-a$, $Ma=9u-a$. Thus before multiplying on the right
by $\operatorname{diag}(1,R)$, the bordered matrix with
$a$ on both sides and core $M$ acts symmetrically on the
remaining three dimensions. In the basis given by $\star,u,a$
its matrix is

$$
\begin{pmatrix}1&9&45\\0&28&9\\3&-1&-1\end{pmatrix}.
$$

It sends $w$ to $28w$ and its square acts by $127I+9ww^T$
in the original Euclidean space, as is checked on these three
basis vectors. The reflection preserves both equations and
makes $G$ integral.

## 3. Choosing the four frames

Given $G$, take integral frames $W_sW_s^T=127I$ with
$W_s\equiv G\bmod3$. Write $D_s=(W_s-G)/3$ and $D=\sum D_s$.
The inversion formulas are

$$
F_0=G+2D/3,\qquad F_s=D_s-D/3 .
$$

Thus integrality is exactly $D\equiv0\bmod3$. Conversely an
integral choice of the five $F$ matrices forces all these
congruences by the forward formulas. In forming the frames,
one can take eight perpendicular vectors of squared length
127 in the prescribed column classes of $G$ modulo three.
For matching the four choices it suffices to add **skew**
matrices modulo three. In fact $G^TG=127I+81J-9bb^T$, so
expanding $W_s^TW_s$ modulo nine shows $G^TD_s$ is skew
modulo three, and $G$ is invertible there.

Here is one choice, written directly as the entries of $T$.
Each five-digit word lists $3+(F_s)_{ij}$ for $s=0,1,2,3,4$.
The border is $4$ at $\star,\star$, with $3+a_i$ and $3+b_j$
elsewhere as specified in Section 1.

~~~
23544 22533 34532 54351 43530 43345 13535 51443
35235 24532 64243 24244 36434 54232 12226 35522
05322 15335 44524 12553 34233 14443 42442 23743
44322 53344 31552 45163 74234 33225 63444 04333
53155 34235 22335 22342 23623 13325 13554 36343
32435 34336 42440 23434 55332 24733 34134 54242
32345 24442 14554 13334 62343 65512 24622 13423
54154 01624 52433 34652 42244 43342 53333 44235
~~~

For verification, subtract three from each digit. The forward
formulas give $G=MR$, and the four row Gram products of the
$W_s$ all have diagonal 127 and zero off the diagonal. The
first rows of $G,W_1,W_2,W_3,W_4$ respectively are

~~~
 7  1  4  4 -1  7  6  2
-5 -5  1  4  2 -2 -6 -4
 1  4  4  1  8 -2  0  5
-2 -2 -2  7  2  1 -6  5
-2 -2 -5 -5 -7  4  0  2
~~~

This checks (1) by (2), using only products of order at most
nine. The plane translations serve to construct $T$ alone.
There is no requirement that a [splitting into seven layers](layers.md)
respect them.
