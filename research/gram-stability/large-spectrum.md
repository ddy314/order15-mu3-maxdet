# When the arithmetic test alone constructs the distance

**Theorem.** Fix $0<\alpha<1/2$. For positive integers $m,j$ with
$1\le j\le m$ and $j\equiv m\bmod2$, put
$$
 d=m/j,\qquad \lambda=(d^2+3)/4,\qquad R=m/\lambda .
$$
Suppose $m$ is sufficiently large in terms of $\alpha$ and
$$
 1+m^{-\alpha}\le R<4/3.
$$
Then two ternary Hadamard matrices of some common order $n$ differ
on exactly $m$ rank-one rectangles of equal area $n/\lambda$.
The rectangles are disjoint in rows and columns. The second matrix
multiplies each by $\omega$. In particular the normalized distance
is **exactly** $R$.

The [inverse theorem](second-distance.md) gives the necessity of
the integer conditions on the whole short interval. Thus for any
fixed $\epsilon>0$, among the rationals in $[1+\epsilon,4/3)$
passing the [integer test](spectrum.md), at most finitely many can
fail to occur. Each small pair $(m,j)$ gives just one value of $R$.
The theorem leaves open small parameters and a shrinking interval
near one. The order $n$ can be very large.

A more precise version only requires, for an absolute constant
$C$ and all sufficiently large $m$,
$$
 R-1\ge m^{-1/2}\exp(C\log m/\log\log m).
$$
Here and below all logarithms are natural.

**Counting distinct ratios.** Let $\mathcal R_M$ consist of the
distinct numbers in $(1,4/3)$ passing the integer test with $m\le M$.
The fraction that do not occur is at most
$$
 M^{-1/2}\exp(O(\log M/\log\log M))=M^{-1/2+o(1)}.
$$

To see this, put $H_M=\exp(C\log M/\log\log M)$. Throughout
the interval we have $j^2=m^2/(4m/R-3)\asymp m$ for large $m$.
For each sufficiently large $m\le M$, values
$1<R<1+H_M/\sqrt m$ allow only $O(H_M)$ integers $j$, since
the derivative of $j$ with respect to $R$ in $(1,4/3)$ is
$O(\sqrt m)$. Thus at most $O(MH_M)$ pairs escape the theorem.
On the other hand
there are $\gg M^{3/2}$ pairs even with $M/2<m\le M$ and
$11/10\le R\le6/5$. The interval for $j$ then has length
$\gg\sqrt M$ and either parity is available.
For $R=a/b$ in lowest terms we have $a\le4mj^2=O(M^2)$, and the
[divisor test](spectrum.md) gives $4bm-3a\mid9a^3$. Each divisor
determines at most one pair. The divisor count of $9a^3=O(M^6)$ is at most
$\exp(O(\log M/\log\log M))$. Indeed the primes at most
$\sqrt{\log M}$ contribute at most
$(1+O(\log M))^{\sqrt{\log M}}$, and the remaining factors
have total multiplicity $O(\log M/\log\log M)$. Each exponent
$e$ contributes $e+1\le2^e$. This proves the assertion even after
removing repetitions.

## 1. What the inverse problem asks us to construct

Write $K=\mathbb Q(\omega)$, $\mathcal T=\operatorname{conv}(\mu_3)$.
It suffices to construct a Hermitian involution $L$ of size $m$ with
diagonal $-1/d$ and a positive rational diagonal matrix $P$ such that
$$
 M=P^{-1/2} L P^{1/2}\ \text{has entries in }K,\qquad
 \tfrac d2 M_{xy}\in\mathcal T\quad(x\ne y). \tag{1}
$$
Indeed put
$$
 F=I+\bar\omega(I+dM)/2,\qquad F'=F+(\omega-1)I .
$$
These matrices have entries in $\mathcal T\cap K$ and diagonals
one and $\omega$. Conjugating by $P^{1/2}$ replaces $M$ by $L$.
Since $((I+dL)/2)^2-(I+dL)/2=(\lambda-1)I$, we get
$$
 FP^{-1}F^*=F'P^{-1}F'^*=\lambda P^{-1}.
$$
This is precisely the sufficient condition in Section 3 of the
[distance theorem](spectrum.md).
After clearing sizes and [lifting](rectangular-lift.md), the changes
are on the claimed rectangles.

The proof has two parts. First split the $m$ coordinates into
groups whose sizes admit exact ternary Hadamard matrices, leaving
a small set of individual points. Along each edge of a graph on
the groups, exchange two nonconstant basis vectors. Second, build
an involution on the group constants and the individual points.
It sets the diagonal and supplies the traces. The freedom in
the rectangle shapes, encoded by $P$, removes every square root
from the compressed entries.

## 2. Choosing the group sizes

Set $\delta=R-1$, so $0<\delta<1/3$ and $d\asymp\sqrt m$.
By the [uniform order theorem, Section 6](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/cf3c5934a478adae7dfac252417bfa775a393991/research/asymptotic-borders/inflation.md)
there is an integer $l=\exp(O(\log m/\log\log m))$ for which
every positive multiple of $l$ at most $m$ admits a ternary
Hadamard matrix. Choose the absolute constant in the refined
hypothesis large enough that
$$
 l+\log d=o(\delta d).
$$
This also holds under the power hypothesis in the theorem for any
fixed $\alpha<1/2$.

Take $h$ to be the least power of three at least $8l$. Let $s$
be a nearest multiple of $8h$ to $m/p_*$, where
$$
 p_*=\frac d2(1+\delta/10).
$$
Leave $r=m-8l\lfloor m/(8l)\rfloor<8l$ individual points.
Partition the others into $s$ groups, arranged in packets of
eight. All the groups in one packet have the same size. Indeed
distribute the integer $(m-r)/(8l)$ as evenly as possible over
$s/8$ packets, then multiply each packet's share by $l$ to get
the size $p_i$ of each of its eight groups.

Thus $s\asymp d$ and $p_i=(m-r)/s+O(l)=p_*+O(l)$.
In particular
$$
 \tfrac d2(1+\delta/12)<p_i<\tfrac d2(1+\delta/8),\qquad
 \tfrac34 s<p_i<(1-\delta/3)s. \tag{2}
$$
For the second pair of inequalities use
$$
 p_i/s=(1+\delta/10)^2/(1+\delta)+O(l/d).
$$
The displayed main term is uniformly greater than $3/4$ on
$[0,1/3]$ and at most $1-\delta/2$ there.

## 3. The individual points and the group constants

Use the normalized constant vectors $v_i=\mathbf1/\sqrt{p_i}$
in the groups. On the individual points followed by these $s$
vectors the involution will be
$$
 \begin{pmatrix}
 -I_r/d &\sqrt w\, Z\\
 \sqrt w\, Z^* & W
 \end{pmatrix},\qquad
 w=1-d^{-2},\qquad W=-I_s+2A+(1+1/d)Z^*Z. \tag{3}
$$
We require $ZZ^*=I_r$ and $A$ an orthogonal projection with
$ZA=0$. These identities immediately give the square of (3)
equal to the identity. Omit the first block and $Z$ terms for
$r=0$.

Take $r$ different rows of the ternary Fourier matrix on the
elementary abelian group of order $h$, possible since $r<h$.
Repeat each column eight times for a packet and repeat the
resulting array $s/(8h)$ times. Divide by $\sqrt s$ to obtain
$Z$. Its rows are orthonormal, it is constant on packets,
$\sqrt s\,Z$ is ternary and $(Z^*Z)_{ii}=r/s$.

To get $W_{ii}=-p_i/d$ prescribe
$$
 A_{ii}=b_i=\tfrac12(1-p_i/d-(1+1/d)r/s).
$$
These are rational, constant on packets and in $[1/5,1/4]$
for large $m$ by (2) and $r/s=o(\delta)$. Their sum is
$$
 t_0=\tfrac12(s-j-r)\in\mathbb Z,
$$
since $\sum p_i=m-r$, $m/d=j$ and $r\equiv m\equiv j\bmod2$.
The next step constructs $A$ rational, orthogonal to the packet
constants and with only $O(\log d)$ entries larger in modulus
than $\delta/1000$ in each row.

## 4. A rational projection with few large entries per row

Pair consecutive coordinates in each packet of eight. Use the
four normalized pair differences as axes. In $t_0\bmod4$ distinct
packets include, in addition, the projection onto the vector
$(1,1,1,1,-1,-1,-1,-1)/\sqrt8$. Put $e_i=1$ on these packets
and zero on the others. This vector is perpendicular to the four
axes and to the packet constant.

In this paragraph index by packets. On the four axes of each
packet we want the corresponding diagonal block of a projection
to equal $a_i I_4$, where
$$
 a_i=2(b_i-e_i/8).
$$
Its contribution to each original diagonal entry is $a_i/2$,
as required. Each $a_i$ is rational in $[1/8,1/2]$, and their
sum over packets is $(t_0-\sum e_i)/4$, an integer.

Combine successive nonintegral entries $a,b$ into $c=a+b-e$
and $e$, where $e=0$ for $a+b\le1$, and $e=1$ otherwise.
Carry the first entry forward, starting a new block whenever it
becomes integral. The final list is integral. Start with the
diagonal projection given by those zeros and ones, four axes
at a time. Reverse the operations as follows.

A packet with diagonal block $e I_4$ has zero cross blocks by
idempotence. Insert the other packet isometrically into the two
by $V=\binom{D_1}{D_2}$ with rational matrices satisfying
$$
 D_1^T D_1=zI_4,\qquad D_2^T D_2=(1-z)I_4,\qquad
 z=(a-e)/(c-e)\in(0,1).
$$
Indeed every positive rational is a sum of four rational squares
by Lagrange's theorem after clearing a square denominator. For
a sum $f^2+g^2+u^2+v^2$ use
$$
 \begin{pmatrix}
 f&-g&-u&-v\\g&f&-v&u\\u&v&f&-g\\v&-u&g&f
 \end{pmatrix}.
$$
Give the orthogonal complement of $V$ in the eight axes value
$e$. Thus the new principal block is $eI_8+(c-e)VV^T$, with
diagonal blocks $aI_4,bI_4$. Old cross blocks are multiplied
by $D_1,D_2$ respectively. This constructs the projection.
Returning from the axes to the original coordinates multiplies
entries by $\pm1/2$ or zero before summation, so rationality
is preserved. Its range is orthogonal to packet constants.
In particular $ZA=0$.

At each reversal the norm carried toward earlier packets is at most
$\sqrt{7/8}$. In fact $z=a/(a+b)\le1-b$ for $a+b\le1$ and
$z=(1-a)/(2-a-b)\le b$ otherwise. Between packets at positions
$i<k$ in a common block the cross term has norm at most one when
packet $k$ is split off. Each intermediate reversal down to
$i+1$ multiplies it by a matrix $D_1$. Thus its final norm is at
most $(7/8)^{(k-i-1)/2}$. Different blocks do not interact.
Since $\log(1/\delta)=O(\log d)$, the promised count follows.

By (3), $W_{ik}$ belongs to $K$. For $i\ne k$, now indexing by
groups, positivity of $A$ gives
$$
 |W_{ik}|\le2\sqrt{b_i b_k}+(1+1/d)r/s\le 1/2+o(\delta).
 \tag{4}
$$
Declare $ik$ forbidden when $|W_{ik}|>\delta/100$.
Then the maximum forbidden degree $f$ is $O(\log d)$ since
$r/s=o(\delta)$.

## 5. Where to exchange basis vectors

There is a simple graph on the groups with degrees $p_i-1$ using
no forbidden pair. We prove this in the complement. Include all
forbidden edges there, of degrees $f_i$. The remaining degrees
are $r_i=s-p_i-f_i$, of even sum since $s$ and $\sum_i p_i=m-r$ are even.
For $u=\max r_i$ we have
$$
 \delta s/3-f\le u\le s/4,\qquad \min r_i\ge 4u/5 .
$$
Indeed $u-\min r_i\le l+f=o(\delta s)$ by Section 2.

On allowed pairs take a graph $G$ of maximum edge count with
degrees at most $r_i$. If any deficits remain, the deficient
vertices are pairwise adjacent or forbidden, thus number at most
$u+f+1$. Pick two deficits at vertices $i,j$, allowing $i=j$
for two units at the same vertex. There are at least
$(s-u-f-1)4u/5$ oriented edges in $G$ by counting saturated
vertices. Of these, at most $2(u+f+1)u$ fail the test that their
first vertex $x$ is available to $i$ and their second vertex $y$
to $j$. Here available excludes equality, adjacency and forbidden
pairs. Since $u\le s/4$ and $f=o(s)$, the first bound exceeds
the second. Delete such an available edge $xy$ and insert $ix,jy$.
The new edges are distinct and neither is a loop. Indeed $i=y$
would make $ix$ an existing edge, and similarly $j=x$ is impossible.
The degree bounds hold. This contradicts maximality. Taking the
complement of the union of $G$ and the forbidden edges proves the
claim.

## 6. The exact involution and the triangle

At group $i$ choose a ternary Hadamard matrix of order $p_i$,
which exists by the choice of $l$. Multiply its rows by third
roots so that after division by $\sqrt{p_i}$ the first column
is $v_i$. Assign its other columns bijectively to the neighbours
of $i$ in Section 5. For each edge exchange the two columns
assigned to one another. On the remaining directions use (3).
This defines a Hermitian involution $L$. Its entries within
group $i$, including the diagonal, are $W_{ii}/p_i=-1/d$.
The individual points also have diagonal $-1/d$.

Take $P$ in (1) to have weight $p_i$ throughout group $i$ and
weight $w c^2/s$ on the individual points, where
$c=\lceil\sqrt m\rceil$. These are positive rational numbers.

* Between two groups $i\ne k$, each entry of $M$ from a row
  in $i$ to a column in $k$ is
  $$
   \frac1{p_i}(W_{ik}+\zeta).
  $$
  Here $\zeta=0$ on a nonedge and $\zeta\in\mu_3$ on an edge.
  Indeed the normalization $1/\sqrt{p_i p_k}$ of the two basis
  vectors is multiplied by $\sqrt{p_k/p_i}$. Thus the entry
  belongs to $K$. In $dM/2$ its factor $d/(2p_i)$ is below
  $(1+\delta/12)^{-1}$. On nonedges (4) puts the result in the
  disk of radius $1/2$. On edges $|W_{ik}|\le\delta/100$, so a
  convex combination of the vertex $\zeta$ and points in this
  disk suffices. Both cases belong to $\mathcal T$.
* Between an individual point $t$ and any point of group $i$,
  write $\zeta=\sqrt s\, Z_{ti}\in\mu_3$. By (3) the entries of
  $M$ in the two directions are
  $$
   \frac{\zeta}{c},\qquad \frac{wc}{sp_i}\,\bar\zeta .
  $$
  They belong to $K$. After multiplying by $d/2$ their moduli
  are at most
  $$
   (1+\delta)^{-1/2}(1+o(\delta))<1.
  $$
  Indeed $d/(2\sqrt m)\le(1+\delta)^{-1/2}$,
  $c/\sqrt m=1+O(1/d)$ and $sp_i/m=1+O(l/d)$.
  The phases are third roots.
* Between distinct individual points the entries vanish.
  Within each group the off-diagonal entries of $dM/2$ equal
  $-1/2$, the midpoint of the side opposite one.

This proves (1). The [projection theorem](projection-density.md)
and its [square version](projection-squares.md) allow us to take
**all the changed rectangles to be equal squares**. Indeed,
between distinct groups and at individual points the triangle
inequalities above are strict. For the nonedges use
$(1/2+o(\delta))/(1+\delta/12)<1/2$.
In each pair of opposite entries at least one is scaled up in
modulus when passing from $L$ to $M$, so the inequalities for
$dL/2$ are strict there as well. The remaining off-diagonal
entries of $dL/2$ are side midpoints. The projection
$(I+L)/2$ therefore satisfies the hypothesis after an arbitrarily
small conjugation by diagonal phases as in the square version.
