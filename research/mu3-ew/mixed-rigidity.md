# Rigidity of near-optimal mixed-colour matrices

Let $n$ be odd, divisible by three, and **not a norm** from
$\mathbb Q(\omega)$, where $\omega$ is a primitive third root.
This includes $n\equiv15\pmod{18}$. Set

$$
 Q_*=\frac{15}{2}(n-1),\qquad
 B_*^2=(n-3)^{(n-1)/2}(n+3)^{(n-3)/2}(n^2+3).
$$

**Theorem.** At every such order $n\ge10^6$, every matrix $H$ over
$\mu_3$ with more than one row or column colour satisfies one of the
following alternatives.

* Up to permutations, third-root scalings and conjugation,
  $H$ has the paired form

  $$
  H=\begin{pmatrix}A&\omega^2{\bf1}\\{\bf1}^T&1\end{pmatrix},
  \quad A{\bf1}=A^T{\bf1}=2{\bf1},
  \quad AP=PA,\quad AA^*=nI+3P-J,
  $$

  where $P$ exchanges the partners of a perfect matching.
  Then $Q(H)=Q_*$ and $|\det H|^2=B_*^2$.
* Both $Q(H)>Q_*+0.03n$ and
  $|\det H|^2<B_*^2\exp(-0.005/n)$.

In particular the mixed-colour optimum is sharp whenever the paired
construction exists at such an order. We make no existence assumption.
The theorem leaves open the fully pure case. We first prove the
statement with unspecified positive gap constants for sufficiently
large orders. [Explicit estimates](mixed-constants.md) then give
the constants stated here.

The key point is to turn near equality into a discrete statement.
After a single corner change, the two Gram perturbations are Eisenstein
matrices of squared Frobenius norm at most $n+o(n)$. In the identity
relating the two, a nonzero entry must then almost exhaust the triangle
inequality. Two entries in the same column force the corresponding
rows to be proportional. The kernel obstruction will decide the fate
of the changed corner.

We use the colour congruences and completion of $n-2$ orthogonal rows
from [the completion lemma](two-exceptions.md), and the
[relation bound](degree-bound.md) of §1. Recall that a Hermitian support on $u$ active
vertices whose rows extend by $k$ common coordinates to relations on
$s$ mutually orthogonal columns has each degree at least $x-k$,
where $x=n/(n-s)$. Its degree sum is at least $x(u-1)$ for $k=1$
and $2x(u-2)/3$ for $k=2$. Rank at least two gives $u+k\ge2x$ by
projection. Throughout, $BH(n,3)$ is impossible since $n^n$ is not a
norm.

## 1. Near the benchmark only one exception survives on each side

Work along any sequence with $n\to\infty$ and $Q(H)\le Q_*+o(n)$.
All subsequent conclusions about this sequence are eventual. Write
$G=HH^*$ and $K=H^*H$. Let $I,J$ be largest colour classes on rows
and columns, with complements $E,F$ of sizes $k,l$. Both sizes are
at most two, since at least three exceptions would cost $9(n-3)$.
Write

$$
 G_{II}=nI+3T,\qquad K_{JJ}=nI+3S.
$$

These zero-diagonal Hermitian Eisenstein matrices are nonzero by
completion. Let $u,v$ count active vertices of $T,S$, and $R,C$ be
their sets of isolates. A side with $0,1,2$ exceptions has ordinary
squared Frobenius norm at most $(5/3+o(1))n,(1+o(1))n,(1/3+o(1))n$
respectively, by charging at least three per different-colour pair.
These also bound the ordinary degree sums. A single exception gives
$Q\equiv6\pmod9$, precluding a pure opposite side.

We use a simple rank observation. If a support has $u$ active vertices
and its squared Frobenius norm is $D$, then at most $3(D-u)$ active
vertices are outside components consisting of a single unit edge.
Indeed a component of order $a\ge3$ and weight $e$ above the diagonal
has $a\le3(2e-a)$ by connectivity. A nonunit pair also satisfies this
inequality. Thus $u=n-o(n)$ and $D\le n+o(n)$ force rank $n-o(n)$.
On the other hand adding $k$ rows and columns increases rank by at
most $2k$, and $G-nI,K-nI$ have equal ranks.

**Both sides mixed with $l=2$.** Here $v\le n/3+o(n)$.
If $k=1$, the rank observation forces $R\ne\varnothing$.
Restrict $GH=HK$ to $I\times C$ to get

$$ 3TH_{I,C}+G_{I,E}H_{E,C}=H_{I,F}K_{F,C}. \tag{1} $$

For $k=1$, on an isolated row the nonzero exceptional link expresses the sole
row of $H_{E,C}$ in the span of $K_{F,C}$. Every neighbour of a leaf
also has its row on $C$ in this span. There are only $O(1)$ such
neighbours, since $b$ rows of rank at most two there give
$b|C|\le2n$ by the frame bound. Every active tree component has one,
so $u\le n/2+o(n)$. For $k=2$ we already have $u\le n/3+o(n)$.

Hence $H_{R,F}$ has full column rank. Indeed proportionality on $R$
would give an inner product of modulus at least $(3|R|-n)/2$ of order
$n$, whereas each off-diagonal Gram entry is $O(\sqrt n)$. The
opposite condition holds in the same way or by a single column.
Taking a left inverse in (1) on $R$ now expresses the rows of $K_{F,C}$
in the span of $H_{E,C}$. Thus rows of $T$ extend by $E$ to relations
on $C$, and conversely on the other side. In particular
$(u+k)(v+2)\ge2n$.

For $k=2$ orient so $v\ge u$. For $k=1$ the relation bound gives
$n(u-1)/(v+2)\le n+o(n)$. Either way $v\to\infty$ and
$u+k\le(1+o(1))v$. The opposite degree sum is therefore at least
$2n(v-2)/(3(u+k))\ge(2/3-o(1))n$, a contradiction.

**One pure side.** Take $k=2,l=0$, so $u\le n/3+o(n)$. On
$Y=H_{R,*}$ the identity becomes

$$ 3YS=G_{R,E}H_{E,*}. \tag{2} $$

There is an isolated column. Otherwise $S$ has at least
$n-(5/6+o(1))n$ tree components. Their distinct leaf neighbours give
columns of $Y$ in dimension at most two, impossible by $|R|\ge
(2/3-o(1))n$. At an isolate, (2) makes the two nonzero columns
of $G_{R,E}$ proportional. Thus $YS$ is a nonzero column times a
scaled difference of the exceptional rows, and $v\ge2n/3-O(\sqrt n)$
by their inner product bound.

If $S$ has no leaf, let $b$ degree-two columns have rank $a$.
They use at most $2a$ coordinates by taking a basis. At least $a-1$
independent combinations belong to $\ker Y$, so
$a-1\le2a(u+2)/n$ by projection. Thus $a=O(1)$. Their neighbours
have total degree at least $2b$, and the degree sum is at least
$3v-b+\max(0,2b-6a)\ge3v-3a$, a contradiction.

If leaves exist they all have the same neighbour $j$ since
$\operatorname{rank}(YS)=1$ and $2|R|>n$. Delete $j$ and the leaves,
leaving $w$ active vertices besides the original isolates. Each has a
neighbour in the remaining graph. Isolates and leaves give a set $C^+$
of $n-w-1$ mutually orthogonal columns. On these columns only row $j$
of $S$ may be nonzero and (2) expresses it in the span of $H_{E,C^+}$.
Using $GH=HK$ on $I\times C^+$ now extends rows of $T$ by $E$ to
relations on $C^+$. Consequently

$$
 (u+2)(w+1)\ge2n,\qquad
 \frac{2n(u-2)}{3(w+1)}\le(1/3+o(1))n .
$$

Thus $w\to\infty$ and $u+2\le(1/2+o(1))w$. Conversely $Y_{*,j}$
spans the image of $YS$, so each remaining column of $S$ can be
adjusted at $j$ to belong to $\ker Y$. **Apply the one-coordinate
relation bound to the remaining graph.** Its degree sum is at least
$n(w-1)/(u+2)\ge(2-o(1))n$, exceeding $(5/3+o(1))n$.

## 2. The ordinary weighted degrees are sublinear

We now have $k=l=1$. We prove on both sides that

$$
 \|T\|_F^2=n+o(n),\qquad \max_i(T^2)_{ii}=o(n). \tag{3}
$$

If one side has no isolate its rank is $n-o(n)$ by §1. Thus both
sides have $n-o(n)$ active vertices. Each active degree costs at
least one and the total weighted degree is at most $n+o(n)$,
proving (3).

Suppose both sides have isolates. Scale the exceptional row and
column to ones. The full rank conditions in (1) are now automatic.
Putting $x=n/(v+1)$ gives

$$
 (u+1)(v+1)\ge2n,\qquad x(u-1)\le n+o(n),
$$

and the same with $u,v$ exchanged. Thus $u,v\to\infty$, $u/v\to1$
and $x(u-1)=n+o(n)$. This proves the first half of (3), since
even the unweighted degree sum is at least $x(u-1)$.

For the second half retain the largest coefficient in the proof
of the relation bound. Write $d_i$ for positive support degrees
and $\rho=\max_i(x-d_i)_+/d_i$. That argument gives

$$
 \sum_i(x-d_i)_+\le x+\rho\sum_i(d_i-x)_+.
$$

Indeed the neighbour maxima $b_j$ of the coefficients have sum at
most one, so $\sum_j d_j b_j\le x+\rho\sum_j(d_j-x)_+$.
Here $\rho\le1/2+o(1)$. For $d_i\ge2$ use $d_i\ge x-1$.
At a leaf, (1) and an isolated row force the neighbour's row
on $C$ to be constant. Its inner product with the exceptional row
has modulus at least $(3|C|-n)/2$, hence $|C|\le n/3+O(\sqrt n)$
and $x\le3/2+o(1)$.

Consequently

$$
 n+o(n)\ge\sum_i d_i
 \ge x(u-1)+(1-\rho)\sum_i(d_i-x)_+ .
$$

As $x=o(n)$, the maximum degree is $o(n)$. The difference between
weighted and unweighted degree sums is $o(n)$ as well. This proves (3).

## 3. The exceptional links concentrate at the same value

With the exceptional row and column last and scaled to ones, write

$$
 H=\begin{pmatrix}B&{\bf1}\\{\bf1}^T&1\end{pmatrix},
 \quad g_i=G_{in},\qquad c_j=K_{nj}
$$

on ordinary indices. These are the ordinary row and column sums of
$H$, so the two lists have the same mean $z_0$. Both lists have
squared norm $3(n-1)+o(n)$ by (3) and the energy bound. The last
column of $GH=HK$ gives

$$
 B\bar c=3T{\bf1}+g,\qquad
 \|T{\bf1}\|^2\le\sum_i (T^2)_{ii}^2=o(n^2)
$$

since nonzero Eisenstein entries have modulus at least one.
Thus $\|B\bar c\|^2=o(n^2)$. But $B^*B=nI+3S-J$, so

$$
 \|B\bar c\|^2=n\|c\|^2-\left|\sum_j c_j\right|^2+O(n^{3/2})
 \ \ge\ n\|c-z_0{\bf1}\|^2-O(n^{3/2}).
$$

The same holds for $g$ by adjunction. It follows that some single
Eisenstein integer $z$ of norm three satisfies

$$
 \|c-z{\bf1}\|^2+\|g-z{\bf1}\|^2=o(n).
$$

Indeed all but $o(n)$ entries of the two lists lie within distance
$1/3$ of $z_0$, so they coincide and their common distance from
$z_0$ tends to zero. The norm follows from the energy and the
minimum norm of an exceptional link.

Change only the corner from one to $1-\bar z$ to obtain $X$. Put

$$
 XX^*=nI+3M,\qquad X^*X=nI+3N,\qquad
 M=\begin{pmatrix}T&a\\a^*&\tau\end{pmatrix},
 \qquad
 N=\begin{pmatrix}S&b\\b^*&\tau\end{pmatrix},
$$

where $a=(g-z{\bf1})/3$, $b=\overline{(c-z{\bf1})}/3$ and
$\tau=(3-2\operatorname{Re}z)/3\in\{0,1,2\}$.
The entries of $M,N$ are Eisenstein integers by the colour rule.
By concentration and (3),

$$
 \|M\|_F^2,\|N\|_F^2\le n+o(n),\qquad
 \max_i(M^2)_{ii},\max_i(N^2)_{ii}=o(n). \tag{4}
$$

## 4. Comparing two entries in a column

The exact identity $XNX^*=nM+3M^2$ yields

$$ HNH^*=nM+o(n) \qquad\text{entrywise, uniformly}. \tag{5} $$

Indeed the change of one corner costs at most a constant times
the absolute row sum of $N$ at the last index, which is $o(n)$
by (4). Also $M^2$ has entries $o(n)$ by Cauchy–Schwarz.
The same holds with $M,N$ interchanged and $H$ replaced by $H^*$.

Each entry on the left has modulus at most
$\sum_{j,l}|N_{jl}|\le n+o(n)$. Thus every nonzero entry of $M$ or
$N$, including a possible loop, has modulus one. All nonzero entries
of $M$ have a common sign in $\pm\mu_3$. Indeed rotate the equations
for two oppositely signed entries by their respective conjugate units
and add real parts. Each nonzero $N_{jl}$ contributes at most $3/2$
since the summands have opposite signs. This would give
$2n\le3n/2+o(n)$.

If two rows $i,k$ of $M$ share a nonzero coordinate, rephase a row
of $H$ and the corresponding row and column of $M$ so that the two
entries agree. This preserves (5), even when one entry is diagonal.
Adding the two rotated equations gives

$$
 2n\le 2\|N\|_F^2-
 \sum_{j:H_{ij}\ne H_{kj}}\sum_l|N_{jl}|^2+o(n),
$$

because two distinct third roots sum to a number of modulus one.
Thus the displayed disagreement sum is $o(n)$. Subtracting (5)
for the two rows in any column $h$ now gives
$n|M_{ih}-M_{kh}|\le o(n)$ uniformly in $h$. Hence the rows coincide
after rephasing. Undoing the phases shows that **rows sharing a
nonzero coordinate are proportional**, on both sides.

A loop must now be detached, since any other row incident to its
vertex would be proportional to the loop row yet have zero diagonal.
Every active loopless component is complete bipartite with rank-one
rectangular block. Indeed vertices joined by an even walk have
proportional rows, hence cannot be adjacent, and within each side of
a connected bipartite component all neighbourhoods coincide.

## 5. The loop is forced and determines the matrix

If $\tau=0$, both supports are bipartite with zero diagonal. The
[kernel obstruction](kernel.md) applied to $X\in\mathbb Q(\omega)^{n\times n}$
and $M,N$ forbids this since $n$ is odd and is not a norm.
Therefore $\tau=1$, as it is a nonnegative integer of modulus at most
one. The loop is detached on both sides, giving $a=b=0$.

The last column and row of $MX=XN$ now give
$T{\bf1}=S{\bf1}={\bf1}$. Thus there are no ordinary isolates.
In a component with parts of sizes $d,e$ the only nonzero eigenvalues
are $\pm\sqrt{de}$ by rank one and unit entries. The eigenvalue one
forces $d=e=1$, and the row sums force each edge to be $+1$.
Permute both matchings to the same matrix $P$. The ordinary block
of $MX=XN$ gives $PB=BP$.

Since $\tau=1$ and $|z|^2=3$, conjugate if necessary to make
$z=\omega-\omega^2$. Then $B{\bf1}=B^T{\bf1}=2\omega{\bf1}$.
Multiplying the ordinary rows by $\omega^2$ gives exactly the stated
form with $A=\omega^2 B$. Its exceptional links equal $1-\omega$,
and its ordinary Gram is $nI+3P$. The energy is $Q_*$.
The Schur complement of this Gram block is
$n-3(n-1)/(n+3)$, giving $B_*^2$.

## 6. Uniform gaps

The sequence argument proves an absolute linear energy gap. Otherwise
one could take nonpaired matrices at increasing orders with
$Q\le Q_*+o(n)$. The determinant gap follows as well. Write $L$ for
$-\log(|\det H|^2/n^n)$ and $L_*$ for the analogous reference loss
using $B_*^2$. The formula above gives $L_*=Q_*/n^2+O(n^{-2})$.
If the claimed gap failed, there would be a nonpaired sequence
with $L\le L_*+o(1/n)$. For the eigenvalue deviations $x_i$ of
$HH^*/n$ we have

$$
 L=\sum_i(x_i-\log(1+x_i)),\qquad
 \sum_i x_i^2=2Q/n^2 .
$$

Each summand is nonnegative and bounded away from zero outside any
neighbourhood of zero. Thus $\max_i|x_i|\to0$ and
$L=(1+o(1))Q/n^2$, which implies $Q\le Q_*+o(n)$, a contradiction.
Take the smaller of the two gap constants.
