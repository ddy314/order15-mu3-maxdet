# Removing a second exceptional vertex at order 51

Write $n=51$, $G=HH^*$ and $K=H^*H$ for a ternary matrix $H$.
The energy is $Q=\sum_{i<j}|G_{ij}|^2$ and has the same value for $K$.
The colour of a row or column is its exponent sum modulo three.
For $3\mid n$ the inner product of two rows of the same colour is
divisible by 3 in $\mathbb Z[\omega]$. For different colours its
squared modulus is 3 modulo 9. Both facts follow by expanding
$\omega^a=(1-(1-\omega))^a$ modulo $(1-\omega)^2$ and using
$(1-\omega)^2=-3\omega$. They also apply to columns.

**Claim.** If $Q\le375$ and at least one side has more than one colour,
then each side has a single exceptional vertex and 50 ordinary vertices.

## 1. Frames and active vertices

We record a completion fact. For $3\mid n$, any $n-2$ orthogonal ternary
rows $X$ of length $n$ can be completed to a $BH(n,3)$. Indeed
$L=nI-X^*X$ is positive semidefinite of rank two with diagonal 2.
Its entries have modulus at most 2 and are congruent to $-1$ modulo
$1-\omega$. The norm $a^2-ab+b^2$ thus leaves only $-\mu_3$ and
$2\mu_3$. In a realization of $L$ by vectors in $\mathbb C^2$, those
on a common line differ by third-root phases. Pick one per line,
normalizing pairings with the first to $-1$. For two further lines the
remaining pairing $z$ has modulus one. The three-vector Gram determinant
is $2+2\operatorname{Re}z=0$, hence $z=-1$. At most three lines occur,
since $3I_k-J_k$ must be positive semidefinite. Use as many of
$(1,1),(\omega,\omega^2),(\omega^2,\omega)$ as needed and undo the
scalings. This realizes $L=Z^*Z$ with two ternary rows, as claimed.

There is no $BH(51,3)$, since 17 has odd valuation in $51^{51}$
and even valuation in every nonzero Eisenstein norm. Indeed modulo 17
the norm form vanishes only at zero, as there is no nontrivial cube
root of unity. The completion fact therefore forces a nonorthogonal
pair in every set of at least 49 rows or columns.

Write $51-k$ for the largest row colour class $I$, and $51-l$ for the
largest column class $J$. Vertices outside the largest class are
exceptional. If $k\ge3$ then $Q\ge3k(51-k)\ge432$, and likewise for
$l$. A class of size 50 gives $Q\equiv6\pmod9$. At size 49 the residue
is 6 if the two exceptions have the same colour and zero otherwise,
by counting different-colour pairs. A single colour gives residue zero.
It remains to exclude cases with two exceptions.

Write $G_{II}=51I_{|I|}+3T$ and $K_{JJ}=51I_{|J|}+3S$. The perturbations
$T,S$ are Hermitian with zero diagonal. On each ordinary set join
vertices at the nonzero entries and assign weight equal to the squared
modulus in $T$ or $S$. Vertices meeting an edge are active. Use
$u,v$ for the active counts and $R,C$ for the respective sets of
isolates within the ordinary sets. Write $r=|R|$, $s=|C|$.
Each graph is nonempty. The maximum total weight on a side with
zero, one or two exceptions is respectively 41, 25 or 9.
For two exceptions of different colours the bound improves to 8.

For later use, if $Y$ consists of $s$ mutually orthogonal columns
of $H$, the projection $P=I-YY^*/51$ has diagonal $p=(51-s)/51$.
Any $a$ independent relations on their rows supported on $b$ coordinates
give $a\le pb$, by compressing the projection to those coordinates.
Indeed the conjugate transposes of the relations lie in its image. Also
$|z_i|^2\le p\|z\|^2$ for every $z$ in that image by Cauchy–Schwarz.
Dually, if $b$ rows of $Y$ have rank at most $a$, then $bs\le51a$
by their squared Frobenius norm and the operator norm of $Y$.

## 2. Two mixed sides

Let $k,l>0$, with at least one equal to two. Denote the exceptional
index sets by $E,F$ respectively. On the ordinary rows and isolated
columns the identity $GH=HK$ reads

$$
3T H_{I,C}+G_{I,E}H_{E,C}=H_{I,F}K_{F,C}. \tag{1}
$$

When $H_{R,F}$ has full column rank, restricting (1) to $R$ and taking a
left inverse shows that all rows of $K_{F,C}$ lie in the span of
$H_{E,C}$. Thus every row of $T$ gives a relation on the columns $C$
supported on its neighbours together with $E$. For minimum positive
degree $d$ and rank $a$ of $T$, we obtain

$$
(d+k)(v+l)\ge51,\qquad 102\le51a\le(u+k)(v+l). \tag{2}
$$

Here $a\ge2$ by a principal edge. Also, if $f$ distinct vertices are
neighbours of leaves in $T$, the rows indexed by them and $E$ have
rank at most $k$ on $C$, so $(f+k)s\le51k$. The same conclusions
apply with the sides exchanged given the opposite full-rank condition.
If the graph has $e$ edges, then $u\le e+f$ since
every active component with fewer edges than vertices is a tree
and supplies a neighbour of a leaf.

For checking rank, two ternary rows proportional on $b$ columns have
inner product of modulus at least $(3b-51)/2$, by aligning them and
taking the real part. This applies to columns as well.

**Two exceptions on each side.** We have $u,v\le18$, $r,s\ge31$,
so both full-rank conditions hold. Proportionality on 31 entries
would contribute at least $21^2>375$. Now $(f+2)s\le102$ implies
$f\le1$, giving $u\le10$, and dually $v\le10$. This increases
$r,s$ to at least 39, excluding leaves altogether. Thus $u,v\le9$.
The product bound in (2) forces $u,v\ge8$. Now $d\le18/u\le9/4$,
contradicting the first inequality of (2).

**One row exception and two column exceptions.** Here $s\ge31$.
We first show $r>0$. Otherwise $T$ is a perfect matching of unit
edges, and all its exceptional links are minimal. Hence $G-51I$ has
nullity at most one by its invertible ordinary block. But $K-51I$
has nullity at least $s-2$ by its columns in $C$. This contradicts
equality of the two Gram spectra.

In (1), any isolated row expresses the sole row of $H_{E,C}$ as a
combination of the two rows of $K_{F,C}$, since its exceptional link
is nonzero. Hence the $f$ leaf neighbours together with $E$ have
rank at most two on $C$. We get $(f+1)s\le102$, $f\le2$,
$u\le27$ and $r\ge23$. This gives both full-rank conditions. Indeed,
if the exceptional columns were proportional on $R$, their mutual
squared inner product would be at least 81. Together with 294 for
the different-colour pairs and 9 for an ordinary edge this exceeds
375. The other rank condition is automatic.

The improved inequality $(f+1)s\le51$ now excludes row leaves.
Thus $u\le25$, $r\ge25$. The column side has at most two distinct
neighbours of leaves, so $v\le11$. By (2) the minimum row degree is
at least three, giving $u\le16$, $r\ge34$. Hence there is at most one
column leaf neighbour, so $v\le10$. Now (2) gives $d\ge4$, $u\le12$
and $r\ge38$. There are no column leaves, and $v\le9$.
Formula (2) on the column side forces
$\operatorname{rank}S\le13\cdot11/51<3$. It also gives $v\ge6$.
At $v=6$ the row degree bound improves to $d\ge6$ and $u\le8$,
contradicting the product bound. Thus $v\ge7$.

The active graph of a rank-two Hermitian matrix with zero diagonal is
complete multipartite. More generally this holds up to rank three.
After a possible overall sign change the matrix is a Gram matrix for
a form with one positive square and one or two negative squares.
The active vectors are nonzero isotropic vectors. Scale each first
coordinate to one. The remaining coordinates form a unit vector, and
two of the original vectors are orthogonal precisely when these unit
vectors coincide. This proves the assertion. With minimum degree two
a complete multipartite graph on $v\ge7$ vertices has at least
$2(v-2)>9$ edges, a contradiction. Indeed for a cap $b\ge v/2$
on part sizes, the largest sum of their squares comes from sizes
$b,v-b$, by transferring vertices to the larger parts.

## 3. Two row exceptions and pure columns

Here $k=2$, $l=0$, the two exceptions have different colours, and the
ordinary row weight $e$ satisfies $1\le e\le8$. Thus
$r\ge49-2e\ge33$. Restricting $GH=HK$ to $R$ and writing
$Y=H_{R,*}$ gives

$$3YS=G_{R,E}H_{E,*}. \tag{3}$$

If all 51 columns are active, the column graph has at least ten
tree components because it has at most 41 edges. The distinct leaf
neighbours give at least ten columns of $Y$ in a subspace of dimension
two by (3), impossible since $10r>102$. Thus $S$ has an isolate.

The isolated column in (3) makes the two nonzero columns of $G_{R,E}$
proportional. After a phase change, $YS$ is a nonzero column times
the difference of the two exceptional rows. The number $v$ of active
columns therefore satisfies

$$
v\ge34-\tfrac23\sqrt{75-9e}>28. \tag{4}
$$

Indeed the exceptional rows agree in at most
$17+\tfrac23|G_{12}|$ places, using $1,2$ as their labels, and
$|G_{12}|^2\le369-294-9e$ since $Q\equiv0\pmod9$ here.
On $C$ the exceptional rows agree.
By (1) with empty $F$, the row leaf neighbours are proportional to them
there. In particular $(f+2)s\le51$. The rank-one property also controls
the leaves of the column graph.

**Absorbing a star.** All leaves of $S$, if any, have the same
neighbour $j$, since $2r>51$ and $\operatorname{rank}(YS)=1$.
Suppose there are $b>0$ such leaves. Then $Y_{*,j}$ spans the image
of $YS$. Every other column of $S$ can be adjusted at coordinate $j$
to lie in the kernel of $Y$. Remove $j$ and the leaves. The remaining
$w=v-b-1$ active vertices each have degree at least

$$ d_0=\left\lceil51/(u+2)\right\rceil-1 $$

in the remaining graph, by the projection test on the adjusted column.
Indeed each remaining vertex has some neighbour other than $j$.
We also have $b+wd_0/2\le41$.

Now enlarge $C$ to $C^+$ by adding the $b$ leaves. These columns of
$H$ are mutually orthogonal. On $C^+$ the only possibly nonzero row
of $S_{*,C^+}$ is $j$. By (3) that row is a combination of
$H_{E,C^+}$. Substituting in (1), now with the term
$3H_{I,j}S_{j,C^+}$ on the right, again gives relations supported on
row neighbours and $E$. Hence

$$
(d+2)(w+1)\ge51,\qquad (f+2)(50-w)\le102. \tag{5}
$$

The row minimum degree satisfies $d\le3$, since $du\le16$ and
$d<u$. Thus $w\ge10$. If $T$ has no leaves, then $u\le8$ and
$d_0\ge5$, giving $41\ge b+5w/2\ge28+3w/2$, impossible.
If it has a leaf, then $d=1$, $w\ge16$ and $(f+2)s\le51$ on
the original $C$, so $s\le17$ and $v\ge34$.

If $u\ge15$, at least $4u-48\ge12$ row vertices are in single-edge
components. Indeed a connected graph of size $a\ge3$ and edge count
$c$ has $a\le3(2c-a)$, and the total excess $2c-a$ summed over
active components is at most $16-u$. This gives $f\ge12$,
contradicting (5) since $u\le16$ gives $d_0\ge2$ and $w\le40$.
Thus $u\le14$, $d_0\ge3$ and
$41\ge b+3w/2\ge33+w/2$. We must have $w=16$. Now (5) gives
$f\le1$, whence $u\le9$ and $d_0\ge4$, again impossible.

**Short columns without leaves.** We now know $v\le41$, so $s\ge10$.
Consequently $f\le3$ and $u\le11$. Let $b$ count columns of $S$
of degree two, and $a$ be their rank. A basis of these columns uses at
most $2a$ coordinates. At least $a-1$ independent combinations lie in
the kernel of $Y$ by (3). The projection bound gives

$$ a-1\le2a(u+2)/51, $$

so $a\le2$. All $b$ short columns have their neighbours among at
most $2a$ vertices. Those vertices have total degree at least $2b$.
Counting the excess above degree three and subtracting one for each
degree-two vertex gives

$$
82\ge\sum\deg\ge3v-b+\max(0,2b-6a)\ge3v-3a .
$$

Thus $v\le29$, so $s\ge22$ and $(f+2)s\le51$ excludes row leaves.
Now $u\le8$, so the same projection bound gives $a\le1$ and then
$v\le28$, contradicting (4). This completes the proof.
