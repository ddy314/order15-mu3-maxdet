# Projecting the exceptional rows at order 51

Let $H$ be ternary of order $n=51$, $G=HH^*$, $K=H^*H$,
$Q=\sum_{i<j}|G_{ij}|^2$, and put $B_*^2=48^{25}54^{24}\cdot2604$.
The colour of a row or column is its exponent sum modulo three.

**Theorem.** Suppose that at least one side has more than one colour.
Under **either** of the hypotheses
$$
 Q\le375\qquad\text{or}\qquad |\det H|^2\ge B_*^2,
$$
each side has one exceptional index and 50 indices of one colour.
In particular there is no energy cutoff in the determinant assertion.

The main point is to measure the cost of projecting the exceptional
rows on the ordinary ones. With two exceptions, their difference is
a particularly expensive direction once they agree on many positions.

## 1. Frames, colours and completion

For $3\mid n$ the inner product of rows of the same colour is
divisible by 3 in $\mathbb Z[\omega]$. For different colours its
squared modulus is 3 modulo 9. Indeed expand
$\omega^j\equiv1-j(1-\omega)\bmod 3$ and use $(1-\omega)^2=-3\omega$.
In the second case division by $1-\omega$ leaves an element nonzero
modulo that prime, of norm one modulo three. The rules apply to
columns too.

For $3\mid n$, any $n-2$ orthogonal ternary rows $X$ of length $n$
can be completed to a $BH(n,3)$. Indeed $L=nI-X^*X$ is positive
semidefinite of rank two with diagonal 2. Its entries have modulus
at most 2 and are congruent to $-1$ modulo $1-\omega$. The norm
$a^2-ab+b^2$ leaves only $-\mu_3$ and $2\mu_3$. In a realization
by vectors in $\mathbb C^2$, those on a common line differ by
third-root phases. Pick one per line, normalizing pairings with the
first to $-1$. For two further lines the remaining pairing $z$ has
modulus one. The three-vector Gram determinant is
$2+2\operatorname{Re}z=0$, hence $z=-1$. At most three lines occur,
since $3I_k-J_k$ must be positive semidefinite. Use as many of
$(1,1),(\omega,\omega^2),(\omega^2,\omega)$ as needed and undo
the scalings. This realizes $L$ by two ternary rows.

At 51 this completion is impossible, since the inert prime 17 has
odd valuation in $51^{51}$ and even valuation in every nonzero
Eisenstein norm. Indeed modulo 17 the norm form vanishes only at
zero, as there is no nontrivial cube root of unity. Thus any class
of at least 49 indices contains a nonorthogonal pair.

For a matrix $Y$ of $s$ mutually orthogonal columns of $H$, the
projection $I-YY^*/51$ has constant diagonal $p=(51-s)/51$.
Its range contains the adjoints of the row relations of $Y$.
Thus $a$ independent relations on $c$ coordinates require $a\le pc$,
by compressing and taking the trace. Each vector in that range
satisfies $|z_i|^2\le p\|z\|^2$ by Cauchy–Schwarz. Conversely,
$c$ rows of $Y$ of rank at most $a$ have $cs\le51a$ by their
Frobenius and operator norms. The transposed statements also hold.

## 2. A bound on the projected lengths

Work on one side, say the rows. If the largest colour has size
$m=51-k$, write the row Gram as
$$
 G=\begin{pmatrix}D&U\\U^*&B\end{pmatrix},
 \qquad D=51I_m+3T,\quad e=\|T\|_F^2/2 .
$$
The entries of $T$ are Eisenstein integers. Call $m$ rows ordinary,
the other $k$ exceptional. If $Q\le375$, then $Q\ge3km$ already gives
$k\le2$ and the ordinary weight $e$ is at most 25 or 9 for
$k=1$ or 2. In this section assume instead $|\det H|^2\ge B_*^2$.
Then
$$
 \mathcal L=-51^2\log(|\det H|^2/51^{51})<371.1 .
$$
Indeed after division by $51^2$ the benchmark loss is
$-25\log(1-x)+\log(1+y)-\log(1+z)$, with
$x=9/51^2,y=3/51,z=3/51^2$. Use the upper bounds
$x+x^2/(2(1-x))$, $y-y^2/2+y^3/3$ and $-z+z^2/2$ for the
three log terms before the factor 25.

The [moment inequality](third-moment.md) gives
$\mathcal L\ge Q/(1+2\sqrt{2Q}/153)$, using the spectral bound
on the cubic moment. Hence $Q<531$ and $k\le3$ since $m\ge17$.
For $k>0$ let
$$
 C=B-U^*D^{-1}U,\qquad t=\operatorname{tr}(U^*D^{-1}U).
$$
The trace measures the total squared lengths of the projections.
We have
$$
 t\ge \frac{3km}{51+6e/m}. \tag{1}
$$
Indeed, for a column $g$ of $U$ take $a_i=g_i/|g_i|$. Then
$|a^*g|\ge\sqrt3 m$ and $a^*Da\le51m+6e$ since
$|T_{ij}|\le|T_{ij}|^2$. Apply Cauchy–Schwarz to each
$g^*D^{-1}g$. The same argument works separately on any union
of connected components of the support of $T$.

For $k=3$ we have $e\le10$ since $Q\ge432+9e$. But (1) then
gives $51t>371.1$. This is impossible, since $\det D\le51^m$
and $\det C\le(51-t/k)^k$. For $k=1,2$ the moment inequality
on $D$ and the latter bound on $C$ give
$$
 \mathcal L\ge\frac{9e}{1+2\sqrt{2e}/51}+51t+\frac{t^2}{2k}. \tag{2}
$$
Substitute (1). The result is increasing for $0\le e\le59$.
Indeed the derivative of the first term exceeds four, and the
magnitude of the other derivative is at most $58\cdot36/51^2<1$.
At $(k,e)=(1,34),(2,10)$ the result exceeds 373 and 371.5,
respectively. Hence
$$
 \begin{array}{c|cc}
 k&1&2\\\hline
 e\text{ at most}&33&9 .
 \end{array} \tag{3}
$$

We need two more consequences when $k=2$. Then $5.64<t<7.1$
by (1) and (2). Since $\operatorname{tr} C<96.36$ and
$\det C\ge51^2\exp(-371.1/51^2)>2255$, both eigenvalues of
$C$ exceed 40. For the numerical comparison use the degree-three
Taylor lower bound for the exponential and
$40(96.36-40)<2255$.

Also $Q<432$. To see this, write $a=|B_{12}|$ and
$\|U\|_F^2=294+9w$ with $w\ge0$. At most $2e$ ordinary vertices
touch an edge. On the rest $D^{-1}=I/51$, while on the active part
it dominates $I/(51+3\sqrt{18})$. Thus
$$
 51t\ge294-2.4e+7.2w ,
$$
since the active part carries at most $12e+9w$ squared link mass
and $51/(51+3\sqrt{18})>0.8$. The off-diagonal entry of $C$ has
modulus at least $(a-t/2)_+$, by positivity and trace $t$ of
the subtracted matrix. Thus $\det C\le(51-t/2)^2-(a-t/2)_+^2$.
This adds at least $1.1(a-t/2)_+^2$ to (2), since
$51^2/(51-t/2)^2>1.1$. Completing the square gives
$1.1(a-t/2)_+^2\ge0.6a^2-1.32t^2/4$. Therefore
$$
 \mathcal L
 \ge294+5.3e+7.2w+0.6a^2-0.32t^2/4
 \ge294+0.6(Q-294)-0.1e-0.08t^2 .
$$
Here the ordinary term in (2) exceeds $7.7e$.
At $Q\ge432$ the result exceeds 371.1, proving the claim.

## 3. Reading relations from the two Grams

Suppose a side has two exceptions. The exceptional pair has inner
product of modulus less than 11. Indeed $B\succeq C\succ40I$ under
the determinant hypothesis. Under $Q\le375$ its squared modulus is
at most $375-294-9=72$ by §1. After rephasing, two ternary vectors
agreeing on $r$ entries have real inner product at least $(3r-51)/2$.

Let $I,J$ be the ordinary sets on rows and columns and $E,F$ the
exceptional sets of sizes $k,l$ respectively. On these ordinary sets
use $G_{I,I}=51I+3T$, $K_{J,J}=51I+3S$. In the graph of each
perturbation join vertices at a nonzero entry. Write $u,v$ for
the numbers of active vertices, $R,C_0$ for the two sets of
ordinary isolates, and $r,s$ for their sizes. The weight of each
edge is its squared modulus, at least one.

We use three facts. First, for a graph of weight $e$ with $f$
distinct neighbours of leaves we have $u\le e+f$, since each
nontrivial tree component needs such a neighbour. Second, on
$I\times C_0$ the identity $GH=HK$ becomes
$$
 3T H_{I,C_0}+G_{I,E}H_{E,C_0}=H_{I,F}K_{F,C_0}. \tag{4}
$$
If $H_{R,F}$ has full column rank then, on restricting to $R$,
the rows of $K_{F,C_0}$ belong to the span of $H_{E,C_0}$. Every
row of $T$ thus extends by $k$ common coordinates to a relation
on the $s$ orthogonal columns. The rows at neighbours of leaves
together with $E$ have rank at most $k$ there, so $(f+k)s\le51k$.
Rank at least two for $T$ gives $(u+k)(v+l)\ge102$ by §1.

Third, the [degree lemma, §1](degree-bound.md) gives
$$
 \sum_i d_i\ge x(u-k),\qquad x=51/(v+l), \tag{5}
$$
for the positive support degrees in this situation, provided each
is at least $x/2$. This is automatic for $k=1$ and for $k=2$ with
$x>3$, as $d_i\ge x-k$ and $d_i$ is integral. At $k=2$ we can
always replace $x$ by $2x/3$. Only the abstract degree lemma is
used, so the proof does not rely on any later application of it.
All three facts also apply with the sides exchanged.

**Two exceptions on both sides.** Here $u,v\le18$, so $r,s\ge31$.
Both rank conditions hold, since proportionality on 31 entries
would force inner product modulus at least 21. Take $u\ge v$.
Then $(u+2)(v+2)\ge102$ gives $u\ge9$, but (5) gives
$18\ge34(u-2)/(v+2)>18$.

## 4. One row exception and two column exceptions

Now $u\le50$, $v\le18$, $s\ge31$. Write $e$ for the row weight.
In (4) the rows of $H_{I,C_0}$ at the $f$ distinct neighbours of
row leaves belong to the span of $H_{E,C_0}$ and $K_{F,C_0}$.
Thus $(f+1)s\le153$, $f\le3$, and $u\le e+f\le36$.
In particular $r>0$. At any isolated row the exceptional link is
nonzero, so $H_{E,C_0}$ is itself in the span of $K_{F,C_0}$.
Consequently $(f+1)s\le102$, $u\le35$ and $r\ge15$.
On the column side the corresponding full rank condition holds
since $E$ has just one index. Hence for the column leaf neighbour
count $f'$ we have $(f'+2)r\le102$. This gives $f'\le4$,
$v\le13$ and $s\ge36$, so $f\le1$.

**Independent exceptional columns on $R$.** If $H_{R,F}$ has rank
two, (5) gives $u\le1+66(v+2)/51\le20$. Thus $r\ge30$, $f'\le1$
and $v\le10$. Repeating gives $u\le16$, $r\ge34$ and now $f'=0$.
Indeed the only possible equality with $f'>0$ would have $r=34$
and three columns of rank at most two on those rows. Both nonzero
singular values of this submatrix must be $\sqrt{51}$ by the squared
Frobenius norm 102. Thus its columns are orthogonal to every remaining
column on $R$, since those rows are orthogonal of squared norm 51.
This is impossible at length 34.

Hence $v\le9$ and $u\le15$. Now $51/(u+1)>3$, so (5) on the other
side gives $v\le2+18(u+1)/51$. Together with the first inequality
for $u$ this gives $v\le6$ and $u\le11$. But $(u+1)(v+2)<102$.

**Proportional exceptional columns on $R$.** First we prove $r\ge23$.
If $Q\le375$ we already have $u\le e+1\le26$. Under the determinant
hypothesis suppose $u\ge28$, so $27\le e\le33$.
Let $a$ be the rank of the degree-one and degree-two rows of $T$
together. Take a basis of them, starting with a leaf if possible.
Let $p$ be the number of coordinates used by this basis.
The images of these rows on the $s$ columns in (4) belong to the
span of the two rows of $K_{F,C_0}$, which already contains the
row of $H_{E,C_0}$. Thus including the exceptional coordinate gives
at least $a-1$ independent relations on at most $p+1$ coordinates.
Hence
$$
 51(a-1)\le15(p+1).
$$
Without leaves $p\le2a$ gives $a\le3$. If there are $b$ degree-two
rows their neighbours therefore occupy at most six coordinates, with
degree sum at least $2b$. Counting excess above degree three yields
$66\ge3u-b+\max(0,2b-18)\ge3u-9$, impossible.

With $\ell>0$ leaves, $p\le2a-1$ gives $a\le2$, so $p\le3$.
All neighbours of the short rows occur among these $p$ coordinates.
The same count gives
$$
 2e\ge3u-2\ell-b+\max(0,\ell+2b-9)
 \ge3u-\tfrac32\ell-\tfrac92 .
$$
Consequently $\ell\ge53-4e/3$. As $f\le1$, no two leaves are
adjacent. Delete the leaves from $D$ and let $z$ be the remaining
edge weight, at most $7e/3-53$. In the Gram determinant calculation,
restore each leaf after its neighbour. An edge of weight $w$ reduces
the squared residual length from 51 to at most $51-9w/51$ by
projection on that neighbour alone. Thus each costs at least $9w$
in scaled log loss. Applying (2) to the remaining ordinary part and
keeping the original Schur term gives
$$
 \mathcal L\ge9(e-\rho(z))+51t+t^2/2,\qquad
 \rho(z)=\frac{2z\sqrt{2z}}{51+2\sqrt{2z}} .
$$
For $0\le z\le24$ we have $0\le\rho'(z)<0.3$, by differentiation.
Thus $9(e-\rho(z))\ge9(27-\rho(10))>229.5$. Also
$t\ge150/(51+198/50)$ by (1), giving $51t+t^2/2>142.9$.
This contradiction proves $r\ge23$.

Scale the two exceptional columns to ones on $R$, using also row
scalings, and make the exceptional row one on $C_0$ by column
scalings. The exceptional columns have mutual inner product with
real part at least nine. This already excludes $Q\le375$ by the
bound 72 above. For the determinant hypothesis, (4) on $R$
now gives a common row link $\gamma=G_{i,E}$ on $R$ and
$$ K_{1j}+K_{2j}=\gamma \quad(j\in C_0), $$
using $1,2$ for the exceptional columns.

In fact $|\gamma|^2=3$. Otherwise $|\gamma|^2\ge12$ and the
ordinary isolates plus (1) on the active part give for the row side
$$
 t\ge12r/51+\frac{3(50-r)^2}{51(50-r)+198}>6.8 .
$$
The expression increases with $r$, and already exceeds 6.8 at 23.
But $51t+t^2/2+t^3/153>371.1$, impossible by the first three
terms of the Schur log loss.

In the column Schur complement test the unit difference
$(1,-1)/\sqrt2$. Before projection its squared length is at most
$51-9$. At each ordinary isolate the two links have squared moduli
at least three and their sum has squared modulus three. Thus the
projection removes at least $9s/(2\cdot51)$ by the parallelogram
law. This leaves less than 40, contradicting §2.

## 5. Two row exceptions and pure columns

Here $u\le18$, $r\ge31$. Write $d_S$ for the degree sum of $S$.
It is at most $2Q/9$. Under the determinant hypothesis $Q<432$
and $9\mid Q$, so $d_S\le94$. At $Q\le375$ we get $d_S\le82$.
On $Y=H_{R,*}$ the intertwining identity gives
$$
 3YS=G_{R,E}H_{E,*}. \tag{6}
$$
There is an isolated column. Otherwise the column graph has at least
$51-47=4$ tree components. Their leaf neighbours give at least four
columns of $Y$ in a space of dimension at most two, impossible since
$4r>102$.

At the isolate the two exceptional rows may be scaled to agree.
Then $G_{R,E}=(g,-g)$ with every $|g_i|^2\ge3$. Thus $YS$ has rank
one, and the two exceptional rows agree at every isolated column.
If $z$ is their inner product, then $v\ge34-2\operatorname{Re}z/3$.
Under the determinant hypothesis, testing the unit difference of
the exceptional rows in the Schur complement gives
$$
 40<51-\operatorname{Re}z-6r/51.
$$
Thus $v\ge30$. At $Q\le375$ use $|z|^2\le72$ to get $v\ge29$.
In both cases
$$ d_S\le94,\qquad v\ge29,\qquad d_S-2v\le34. \tag{7}$$

Let $f$ count distinct neighbours of row leaves. Since $H_{E,*}$
has two identical rows on $C_0$, (4) with $F$ empty gives
$(f+2)(51-v)\le51$. Also $f\ge u-9$.

**No column leaves.** Put $x=51/(u+2)$ and $y=\min(4,x)$.
We claim $d_S\ge y(v-y)$. Indeed any $a$ independent columns
of $S$ have at least $a-1$ independent combinations in $\ker Y$
by (6). Thus the union of their supports has size at least
$(a-1)y$. In the proof of the [degree lemma](degree-bound.md),
this gives $\sum_{i\in B}(y-d_i)\le y$ on the chosen basis of
short columns. The proof then gives the claim with $y$ in place of
the common coordinate allowance, since all degrees are at least
$2\ge y/2$. It follows that
$v\le94/y+y\le39.5$ since $y\ge51/20$. Hence $f\le2$,
$u\le11$ and $y\ge51/13$. Repeating gives $v<29$, impossible.

**Column leaves.** They all have one neighbour $j$, since their
neighbour columns in $Y$ lie in a common line by (6) and $2r>51$.
Remove the $\ell$ leaves and $j$, leaving $w=v-\ell-1$ active vertices.
Each has another neighbour besides any edge to $j$.
The original isolates together with the leaves form $50-w$
orthogonal columns $C^+$. On them the only possible nonzero row
of $S$ is $j$. By (6) that row belongs to the span of $H_{E,C^+}$.
Thus (4), now with the additional term $3H_{I,j}S_{j,C^+}$ on the
right, extends every row of $T$ by $E$ to a relation on $C^+$.
Consequently
$$
 (u+2)(w+1)\ge102,\qquad (f+2)(50-w)\le102. \tag{8}
$$
Conversely, column $j$ of $Y$ spans the image of $YS$. Any column
of $S$ can be adjusted at $j$ to lie in $\ker Y$. The remaining
graph therefore has the one-coordinate form of the degree lemma.
Counting its edges and the leaf edges gives
$$
 d_S\ge2\ell+x(w-1)=2v-2+(x-2)w-x,\qquad x=51/(u+2).
$$

If $u\ge10$, then $f\ge u-9$ implies
$v\ge51-51/(u-7)$ and $w\ge50-102/(u-7)$ by (8).
Thus
$$
 d_S\ge \frac{102}{u-7}+
 \frac{51}{u+2}\left(49-\frac{102}{u-7}\right)>94 .
$$
After clearing positive denominators the last comparison is a
concave quadratic inequality, strict at 10 and 18.

If $u\le9$, (7) gives $w\le(36+x)/(x-2)<16$. Now $51/(w+1)>3$,
so the full degree lemma on the row side with $C^+$ gives
$51(u-2)\le18(w+1)$. Hence $u\le7$ and $w\le11$.
Each active row has degree at least $51/(w+1)-2>2$ by the
projection test, so $u\le6$. Now $w\le(36+x)/(x-2)<10$,
contradicting (8).

This excludes every possibility with two exceptions. Finally,
one exception gives $Q\equiv3\cdot50\equiv6\bmod9$, precluding
a pure opposite side. This proves the theorem.
