# A degree bound from a family of relations

This note gives a finite analogue of a partition bound over the
third roots, valid at general orders. The input is the interaction
between the row and column partitions. Treating each sparse relation
separately would lose one or two coordinates on every row.
Charging the loss to a basis makes it a single loss over the graph.

**Theorem.** Let $3\mid n$, suppose no $BH(n,3)$ exists, and let $H$
have more than one exponent-sum colour among its rows or columns.
Then

$$ Q(H)\ge\frac{15}{2}n-9\sqrt n-3 . \tag{1} $$

In particular, whenever the [paper's construction](../../paper/paper.tex)
at $n=18s-3$ exists, the mixed-colour maximum $D_{\rm mix}(n)$ satisfies

$$
\log\frac{D_{\rm mix}(n)}{n^{n/2}}
=-\frac{15}{4n}+O(n^{-3/2}).
$$

The latter statement is uniform over those orders and requires no
assumption that they are infinite. A pure-colour matrix beating the
construction remains possible. The [order-51 argument](one-exception.md)
gives a sharper finite result for mixed colours.

## 1. Charging the neighbours of short rows

Let $T$ be Hermitian with zero diagonal on $u$ active vertices, with
support degrees $d_i>0$. Suppose a space of relations has the following
properties.

* Each row of $T$ can be extended by $k$ common extra coordinates
  to a vector in the space.
* Any $a$ independent vectors in the space use at least $ax$
  coordinates in their union of supports.

Here $x>0$ is real. If every $d_i\ge x/2$, then

$$ \sum_i d_i\ge x(u-k). \tag{2} $$

In fact $d_i\ge x-k$ always. Thus the extra hypothesis is automatic
for $k=1$, since $d_i\ge1$, and for $k=2$ when $x>3$, by integrality.
For $k=2$ one can always use (2) with $2x/3$ in place of $x$.
When $x\le3$ even degree one suffices, and when $x>3$ the original
bound applies.

To prove (2), call rows with $d_i<x$ short and set
$c_i=(x-d_i)/d_i$ on these rows, zero elsewhere. Thus $0\le c_i\le1$.
Process short rows of $T$ in increasing order of degree, retaining
a row whenever it is independent of the earlier retained rows.
For the resulting set $B$ we have

$$
\sum_{i\in B}(x-d_i)\le k,
$$

since the extended rows are independent on at most
$k+\sum_{i\in B}d_i$ coordinates. For any vertex $j$ put
$b_j=\max_{i\sim j}c_i$. A discarded row has no neighbour outside
the union of its predecessors' neighbourhoods. Thus the maxima are
already attained using the retained rows wherever positive, so
$\sum_j b_j\le\sum_{i\in B}d_ic_i\le k$. Now

$$
\sum_i(x-d_i)_+
=\sum_j\sum_{i\sim j}c_i
\le\sum_j d_j b_j
\le xk+\sum_j(d_j-x)_+ .
$$

Rearrangement proves (2).

For a set $Y$ of $s$ mutually orthogonal columns of $H$ the relations
among its rows have this property with $x=n/(n-s)$.
The projection $I-YY^*/n$ has diagonal $1/x$ and contains the conjugate
transposes of the relations in its range. Compress to their common
support and take the trace. We will also use the dual observation
that $b$ rows of $Y$ of rank at most $a$ satisfy $bs\le na$ by
comparing squared Frobenius and operator norms.

## 2. Applying the bound on both sides

Use the colours and graphs of [the completion lemma](two-exceptions.md),
now at general order $n$. Orders 3 and 6 have ternary Hadamard
matrices, so $n\ge9$. Suppose (1) fails. If at least three vertices
lie outside a largest class of size $b$, then
$Q\ge3b(n-b)\ge9(n-3)$, a contradiction. The largest row class $I$
and column class $J$ therefore have sizes $n-k,n-l$ respectively
with $0\le k,l\le2$. Put $G=HH^*$, $K=H^*H$, and

$$G_{II}=nI_{n-k}+3T,\qquad K_{JJ}=nI_{n-l}+3S.$$

Their support graphs have $u,v$ active vertices respectively and
sets $R,C$ of ordinary isolates. Both graphs are nonempty by the
completion lemma. Counting different-colour pairs and then ordinary
edges, the sum of ordinary degrees on a side with $i$ exceptions is
strictly below

$$
B_0=5n/3-2\sqrt n-2/3,\quad
B_1=n-2\sqrt n,\quad B_2=n/3-2\sqrt n+2 .
$$

In particular two exceptions require $n>36$, since $B_2$ must exceed
two. One exception gives energy 6 modulo 9, which rules out a pure
opposite side.

First take both sides mixed. Denote the exceptional sets by $E,F$.
The restriction of $GH=HK$ to $I\times C$ reads

$$ 3TH_{I,C}+G_{I,E}H_{E,C}=H_{I,F}K_{F,C}. \tag{3} $$

If $H_{R,F}$ has full column rank, restriction to $R$ shows that the
rows of $K_{F,C}$ lie in the span of $H_{E,C}$. Thus the rows of $T$
extend by $k$ coordinates to relations on the columns $C$. We can
use §1 with $x=n/(v+l)$, and since $T$ has rank at least two,

$$ (u+k)(v+l)\ge2n. \tag{4} $$

Here are the rank details. Both sets of isolates are nonempty by
the degree bounds, so one exceptional column gives full rank.
If $k=l=2$ then $|R|>2n/3+2\sqrt n-4$. Proportionality of the
exceptional columns there would give inner product modulus at least
$(3|R|-n)/2$, by aligning the phases and taking the real part.
This exceeds $\sqrt{3n/2}$, whereas the squared modulus is at most
$Q-6(n-2)<3n/2$.

For $k=1,l=2$ we still have $|C|>2n/3$.
By (3) on any isolated row, the sole row of $H_{E,C}$ lies in the
span of $K_{F,C}$, since the exceptional link is nonzero.
Thus all neighbours of row leaves together with $E$ have rank at
most two on $C$. There can be at most one such neighbour by
$3|C|>2n$. Every active tree component needs one, so
$u\le B_1/2+1$. Hence $|R|\ge n/2+\sqrt n-2$, again giving
$(3|R|-n)/2>\sqrt{3n/2}$ for $n>36$. This proves the required
rank conditions in both orientations.

**One exception on each side.** Orient so $u\ge v$.
By (4), $u+1\ge\sqrt{2n}$. Then (2) gives degree sum at least

$$ \frac{n(u-1)}{v+1}\ge n-\frac{2n}{u+1}\ge n-\sqrt{2n}>B_1. $$

**A side with two exceptions.** Take $l=2$. If $k=2$ choose $v\ge u$.
If $k=1$, (2) on the row side gives $n(u-1)/(v+2)<B_1<n$,
so $u\le v+2$. In either case $u+k\le v+3$ and
$v+3<B_2+3<n/3$. Thus $x=n/(u+k)>3$ in the column application.
Now (2) and (4) give column degree sum at least

$$ \frac{n(v-2)}{u+k}
\ge n-\frac{5n}{v+3}\ge n-5\sqrt{n/2}>B_2 . $$

This proves (1) when both sides are mixed.

## 3. One pure side

Let $k=2,l=0$, the only remaining possibility up to adjunction.
Here $r=|R|=n-u-2>2n/3$. Restricting $GH=HK$ to $R$ gives

$$ 3YS=G_{R,E}H_{E,*},\qquad Y=H_{R,*}. \tag{5} $$

There is an isolated column. Otherwise the column graph would have
more than $n-B_0/2>3$ tree components, and their distinct leaf
neighbours would give columns of $Y$ in a space of dimension at most
two, contradicting $3r>2n$. At an isolate, (5) implies proportionality
of the two nonzero columns of $G_{R,E}$. After scaling, $YS$ is a
nonzero column times the difference of the two exceptional rows.
Their inner product has squared modulus below $3n/2-9\sqrt n$,
subtracting $6(n-2)$ for the different-colour pairs and 9 for
an ordinary edge. Hence

$$
v\ge\frac23\left(n-\sqrt{3n/2-9\sqrt n}\right).
$$

We use the numerical consequence

$$ B_0-2v+2<7n/20 . \tag{6} $$

Indeed $\frac43\sqrt{3n/2-9\sqrt n}\le\sqrt6(\sqrt n-3)$
by concavity. Substitution gives at most
$n/3+(9/20)\sqrt n-7/2<7n/20$ by completing the square.

If $S$ has no leaf, let $b$ count its degree-two columns and let $a$
be their rank. Their neighbours use at most $2a$ coordinates by
taking a basis. At least $a-1$ independent combinations are in
$\ker Y$ by (5), so $a-1\le2a(u+2)/n<2a/3$ for $a>0$.
Thus $a\le2$. Counting the excess over degree three at those
neighbours gives total degree at least
$3v-b+\max(0,2b-6a)\ge3v-6$. But $v\ge2(n-\sqrt{3n/2})/3$
and $n\ge39$ give $3v-6>B_0$, a contradiction.

**Absorb the leaves into the orthogonal columns.**
If there are $b>0$ leaves, they all share a neighbour $j$, since
the columns of $Y$ at these neighbours span one line by (5) and
$2r>n$. Remove the leaves and $j$, leaving $w=v-b-1$ active vertices.
The isolates and leaves together give a set $C^+$ of $n-w-1$
mutually orthogonal columns. Thus $w>0$ by the completion lemma.
On $C^+$ the only possibly nonzero row of $S$ is $j$.
By (5) this row is a combination of $H_{E,C^+}$. Returning to the
ordinary rows of $GH=HK$, each row of $T$ thus extends by the two
coordinates of $E$ to a relation on $C^+$. Applying §1 with
$x=n/(w+1)$ to rank and degrees gives

$$
(u+2)(w+1)\ge2n,\qquad
\frac{2n(u-2)}{3(w+1)}<B_2<n/3 .
$$

In particular $u+2<(w+9)/2$ and $(w+9)(w+1)>4n\ge156$,
so $w\ge9$ and $w\ge u+2$.

In the other direction, $Y_{*,j}$ spans the image of $YS$.
Every column of $S$ can thus be adjusted at position $j$ to lie in
$\ker Y$. Each of the $w$ remaining vertices has another neighbour
besides any edge to $j$, so after adjustment the relation is nonzero.
The degree in the remaining graph is at least
$d=\lceil n/(u+2)\rceil-1\ge3$, by the projection test.
Counting the $b$ leaf edges and the remaining degrees gives

$$
(d-2)w\le B_0-2v+2<7n/20.
$$

In particular $w<7n/20$. For $39\le n\le144$,
$u+2<B_2+2\le n/5$ by substitution. For $n\ge144$ we have
$u+2<(w+9)/2<7n/40+9/2\le5n/24$. In both ranges,

$$
(d-2)w\ge \left(\frac n{u+2}-3\right)w
\ge n-3(u+2)\ge3n/8 ,
$$

a contradiction. This proves (1).

## 4. The determinant

The [determinant envelope in §3.1](../../paper/paper.tex) is decreasing
in $Q$. At $Q_0=15n/2-9\sqrt n-3$ put $t=\sqrt{2Q_0/(n(n-1))}$.
For sufficiently large $n$ the resulting bound is

$$
\log\frac{|\det H|^2}{n^n}
\le(n-1)\log(1-t/n)+\log(1+(n-1)t/n)
=-Q_0/n^2+O(n^{-3/2}).
$$

For the mixed-colour construction of §2 of the paper the energy is
$15(n-1)/2$. All normalized Gram eigenvalues differ from one by
$O(n^{-1/2})$ because the squared deviations sum to $2Q/n^2$.
The same logarithmic expansion gives the matching lower estimate,
proving the stated asymptotic in the mixed class.
