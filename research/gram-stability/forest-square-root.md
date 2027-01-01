# Completion by matchings below the square-root scale

Let $H$ be any $BH(n,3)$, with rows $b_i$, and choose a uniform
$t$-subset $T$ of row indices to delete. As in
[the disjoint-triple theorem](critical-deletions.md), a triple is closed
when the pointwise product of its three rows is constant. Let
$\mathcal H$ consist of the closed triples in $T$. A matching
is a set of pairwise disjoint triples. We allow the empty set.

**Theorem.** Uniformly in $H$, if
$$
                     t=o(\sqrt n),
$$
then with probability $1-o(1)$ all the following hold.

* The incidence graph of $\mathcal H$ is a forest. In particular
  different triples can meet, but there are no cycles of triples.
* The ternary lines orthogonal to all retained rows are the deleted
  row lines and the six extra lines in the span of each closed
  triple in $T$. Thus their number is $t+6|\mathcal H|$.
* The number of completions, up to permutations and third-root
  multiples of the added rows, is
  $$
                   \sum_{M\text{ matching in }\mathcal H}2^{|M|}.
                   \tag{1}
  $$

In particular this covers $t\le n^{1/2-\epsilon}$ for every
fixed $\epsilon>0$. Section 6 gives a second Poisson
window at $t\asymp n^{2/5}$ for
the first correction to the count $3^{|\mathcal H|}$.

The proof groups the relatively large triple correlations in
trees. Within such a tree we use a conditional distribution on
the two free vertices of a leaf triple. This allows us to remove
the leaf or to force at least two thirds of the squared coefficient
mass onto those two vertices.

## 1. The random forest and the small part of the tensor

All inner products and function norms on columns use the uniform
probability measure. We may assume $t\ge1$. Write
$$
 L=\log n,\quad p=t/n,\quad u=np^2=o(1),\quad
 \eta=\max(u^{1/16},L^{-1}),\quad D=\eta^{-2},\quad \tau=L^{-4}.
$$
Use
$$
       c_{ijk}=\mathbb E b_i b_j b_k .
$$
For fixed $j$ the matrix $(c_{ijk})_{i,k}$ is unitary by the two
orthonormal bases, and an entry with exactly two equal indices is
zero. Call a triple of distinct indices large if $|c_{ijk}|\ge\eta$.
Any pair lies in at most $D$ large triples. The probability of
selecting any prescribed list of $l$ distinct vertices is at most
$p^l$, also for additional vertices conditional on a fixed set
already being selected.

Consider the hypergraph of selected large triples. Its incidence
graph has one node per vertex and one per triple, with the three
obvious links per triple. We call a connected collection of $e$
triples with acyclic incidence graph a tree. It has $2e+1$ vertices.
A fixed abstract tree has at most $n(nD)^e$ embeddings before
selection. Start at one vertex and add each successive triple
through one old vertex, choosing one new index in at most $n$
ways and the last in at most $D$. Specifying one vertex in advance
saves a factor $n$. Specifying two vertices saves $n^2$, since
on the path from the first to the second one more free choice is
replaced by a specified index. There are at most $64^e$ patterns,
by rooting and ordering an incidence tree and writing the up
and down steps of a traversal of its $3e$ links. Thus the expected
number of selected trees of size $e\ge1$ is at most
$$
                      np (64Du)^e .                              \tag{2}
$$

A shortest cycle through $j$ triple nodes uses $j$ distinct
intervening vertices and $j$ further distinct vertices, since
any additional coincidences give a shorter cycle. This includes
$j=2$ when two triples share two vertices. We call a cycle with
this form simple here. There are at most $n^j D^j$ such cycles,
choosing the intervening vertices and then the triples. Since
$Du\to0$, the probability of a cycle is bounded by
$\sum_{j\ge2}(Du)^j=o(1)$. We may work with a forest. Isolated
vertices count as singleton components.

Write $M_0$ for the symmetric trilinear form with coefficients
$c_{ijk}$ on selected triples with distinct indices and modulus
less than $\eta$, zero otherwise. We will prove
$$
      \lambda=\sup_{\|x\|_2=\|y\|_2=\|z\|_2=1}
                      |M_0(x,y,z)|=o(1)                        \tag{3}
$$
in probability. We identify a trilinear form applied to two vectors
with the resulting coefficient vector of the third input. For a
symmetric trilinear form a bound $C\|x\|_2^3$ on its cubic suffices
for the bound $9C/2$ in (3). Indeed evaluate the cubic on the
eight sums $\pm x\pm y\pm z$, multiply by the product of the
signs, sum and divide by $48$.

### Intermediate entries, $\tau\le|c_{ijk}|<\eta$

With probability $1-o(1)$ each pair is in at most two selected
intermediate triples. Indeed the expected number of violations
is at most $n^2p^5\tau^{-6}=o(1)$, since each pair has at most
$\tau^{-2}$ possible extensions.

Independently activate each selected intermediate triple $e$ with
probability $r_e=|c_e|^2/\eta^2$. The sum of these activation
probabilities over all possible extensions of a fixed pair is at
most $D$. Thus the expected number of simple active cycles, averaging
also over selection, is at most $\sum_{j\ge2}(Du)^j=o(1)$, by
the same count as above with weights. Remove one triple of a
shortest remaining cycle until the active system is a forest.
Each cycle used was a distinct simple cycle in the original
active system. Consequently, writing $r'_e$ for the probability
of survival given $T$, we have
$\sum_{e\subseteq T}(r_e-r'_e)=o(1)$ with high probability
by Markov's inequality.

In each surviving forest root every component at one vertex and
mark one of the two child vertices of each triple. No vertex is
marked twice. Averaging gives weights $l_{ei}$ for $i\in e$
with $\sum_{i\in e}l_{ei}=r'_e$ and $\sum_{e\ni i}l_{ei}\le1$.
For $\|x\|_2=1$,
$$
 \sum_e\sqrt{r'_e}\prod_{j\in e}|x_j|
 \le \sum_e\sum_{i\in e}\sqrt{l_{ei}}|x_i|
                              \prod_{j\in e\setminus\{i\}}|x_j|
 \le1 .
$$
Indeed Cauchy's first squared factor is at most one by the vertex
bound. The second is at most $2\sum_{i<j}|x_i x_j|^2\le1$ by
the pair bound. The squared sum of differences between
$\sqrt{r_e}$ and $\sqrt{r'_e}$ is $o(1)$, so replacing $r'_e$
by $r_e$ costs $o(1)$ by Cauchy. Multiplying by $6\eta$ bounds
the absolute cubic contribution of the intermediate triples.

### Entries smaller than $\tau$

Write $a_{ijk}$ for $c_{ijk}$ on these triples with distinct
indices, zero otherwise, before selection. Let $N$ have rows
$i\in T$ and columns ordered pairs $j,k\in T$, with entries
$a_{ijk}$. It suffices to show $\|NN^*\|_{\rm op}=o(1)$.
We separate diagonal entries, centered fluctuations and the
conditional means.

For the diagonal put $w_{ijk}=|a_{ijk}|^2$. For fixed $i,j$
the sum over all $k$ is at most one and individual weights are
at most $\tau^2$. With high probability
$$
               \sum_{k\in T} w_{ijk}\le20\tau^2
                        \quad\text{for all }i,j .
$$
Otherwise the sum of products over ordered lists of ten distinct
selected $k$ is at least $(10\tau^2)^{10}$ by choosing successively.
Its expectation is at most $p^{10}$ for each $i,j$, so the union
bound suffices.

For fixed selected $i$ put $d_i=\sum_{j<k,\ j,k\in T}w_{ijk}$.
Set $h=\lceil L\rceil$ and $v=\sqrt u+L^{-2}$. If $d_i>v$,
we can choose $h$ successive disjoint pairs, retaining at each
step total available weight at least $v/2$, since the weight
lost is at most $40h\tau^2$. The sum of products over such
ordered selections is at least $(v/2)^h$.
Including selection of $i$, the expectation summed over $i$
is at most $np(np^2)^h$, since the unrestricted sum of pair
weights for fixed $i$ is at most $n$. As $np(2u/v)^h=o(1)$,
the diagonal entries $2d_i$ are uniformly $o(1)$ in probability.

For fixed $j$ let $A_j=(a_{ijk})_{i,k}$ and put
$C=\sum_j A_j A_j^*$. Each $A_j$ has squared Frobenius norm at
most $n$ and operator norm at most $1+\tau^{-1}$.
Indeed the entries removed from the original unitary have
absolute row and column sums at most $\tau^{-1}$ by their
squared sums and lower modulus threshold, including the possible
entry one with three equal indices.

For $i\ne l$ condition on $i,l\in T$. The conditional mean of
$(NN^*)_{il}$ is $q_2 C_{il}$ where $q_j$ is the conditional
probability of including $j$ further vertices. The conditional
variance is at most
$$
 O(p^2)\sum_{j,k}|a_{ijk}a_{ljk}|^2
       +O(p^3)\sum_j |(A_j A_j^*)_{il}|^2 .
$$
To check this, use unordered pairs with weights
$a_{ijk}\overline{a_{ljk}}$ and multiply the variance by four.
The disjoint-pair coefficient on the squared total sum is
$q_4-q_2^2\le0$. The coefficient on the sum of squares of
incident sums is $q_3-q_4$, and on the sum of squares of the
pair weights it is $q_2-2q_3+q_4$. Terms touching $i,l$ vanish.
The case $t<2$ is immediate. Summing over $i,l$ with their
selection probabilities gives expected squared Frobenius
fluctuation off the diagonal
$$
                O(n^2p^4+n^2p^5\tau^{-2})=o(1),
$$
using $\sum_i |a_{ijk}|^2\le1$ and the bounds on $A_j$.

For the conditional means let $P=C/n$, so $P$ is positive
semidefinite with diagonal at most one and operator norm at most
$K=(1+\tau^{-1})^2$. In particular $|P_{ij}|\le1$ and
$\sum_j |P_{ij}|^2\le K$. We claim the zero-diagonal restriction
$Z=\operatorname{offdiag}(P_{T,T})$ has operator norm $O(1)$
with high probability. The expected sum over distinct selected
$i,j,k$ of $|P_{ij}|^2|P_{ik}|^2$ is at most $np^3 K^2=o(1)$.
Thus the diagonal of $Z^2$ is bounded by $1+o(1)$, by squaring
each sum and using $|P_{ij}|\le1$. Off the diagonal, put
$P_0=\operatorname{offdiag}(P)$. Expanding over the one or two
intermediate vertices gives
$$
 \mathbb E\|\operatorname{offdiag}(Z^2)\|_F^2
 \le np^3 K^2+p^4\|P_0^2\|_F^2
 \le np^3 K^2+np^4(K+1)^4=o(1).
$$
Indeed the terms with distinct intermediate vertices have a
common inclusion probability, and their sum before selection
is bounded above by the squared norm of the unrestricted square.
This proves the claim. The off-diagonal conditional mean matrix
$q_2 n Z$ consequently has operator norm $O(u)=o(1)$.
Together these estimates give (3).

## 2. Three tests involving small trees

The following events also hold simultaneously with probability
$1-o(1)$. We count all selected trees,
including connected subtrees of components. Write $P_C$ for
projection onto the span of $\bar b_i$ with $i\in C$.

**Projection test.** For every selected tree with vertex set $C$
and $e\ge1$ triples, and every $f$ in the span of the products
$b_i b_j$, $i,j\in C$, we have
$$
            \|P_{T\setminus C}f\|\le \frac{\eta}{e+1}\|(I-P_C)f\|.        \tag{4}
$$
Condition on selection of $C$. Project the product span off
$P_C$ and take an orthonormal basis. The expected sum of squared
projection norms onto $P_{T\setminus C}$ is at most $(2e+1)^2p$.
Thus failure has conditional probability at most $(2e+1)^2(e+1)^2pD$ by Markov's inequality.
Sum using (2) and $Du=o(1)$.

**Two-tree test.** For any two vertex-disjoint selected trees
having at least one triple each, consider a product of at most
four rows or conjugate rows from their union. Reduce exponents
modulo three and cancel neutral factors. If both trees still
occur, the mean of the product has modulus at most $\eta/(e+f+1)^2$, where $e,f$ are the two
numbers of triples.

To prove it fix the two patterns and the positions used.
One tree contributes only one or two distinct indices after
cancellation. In the first case the sum of squared means over
that index is one by Parseval, fixing the other tree. In the
second case fix one of the two indices in at most $n$ ways and
apply Parseval to the other. The embedding counts with one or
two specified indices from Section 1 show that either case saves
a factor $n$ in the sum of squares over the two trees.
For $e,f\ge1$ triples the expected sum of squares, including all
patterns and positions, is thus bounded by
$$
                  O((e+f+1)^4) u\,(64Du)^{e+f}.
$$
The polynomial factor covers choices of at most four signed
positions. Multiplying by $D(e+f+1)^4$ and summing gives $o(1)$,
proving the test.

**Leaf test.** In a selected tree take one triple $\{a,b,c\}$
where $a,b$ occur in no other triple of this tree.
There are three columns of the matrix on which all rows of
the tree other than $a,b$ take fixed respective values, and
on which the two ratios $b_a/b_c,b_b/b_c$ take the three values
$$
                    (v,s\bar v),\qquad v\in\mu_3,              \tag{5}
$$
for some $s\in\mu_3$. The statement includes a single triple.

Write $\theta$ for a list of values on the other rows of the
tree, and put $A=b_a/b_c$, $B=b_b/b_c$. We first show that
simultaneously for all these choices
$$
 \sum_\theta\bigl(|\mathbb E A{\bf1}_\theta|
                   +|\mathbb E B{\bf1}_\theta|\bigr)<\eta/10 . \tag{6}
$$
Fix the rest of the tree, including $c$. Summing
$|\mathbb E A{\bf1}_\theta|^2$ over $a$ and $\theta$ costs at most
one by Parseval and disjointness of the events $\theta$. There
are at most $D$ ways to complete the triple. This saves a factor
$n$ from (2) in the expected sum of squares. The same holds for
$B$. In passing to (6), squaring and using Cauchy costs at most
$2\cdot 3^{2e-1}$ for a tree of $e$ triples. Hence a union bound
over trees, with at most $6e$ choices of the labelled leaf, costs
at most
$$
            O(\eta^{-2})\sum_{e\ge1}
                     e\,3^{2e}p\,(64Du)^e=o(1).
$$

For each $\theta$ consider the $3$-square table of joint masses
of $(A,B)$ with that value list. Increase the entries to make
all row and column sums equal to the largest marginal sum,
distributing the row and column deficits by a nonnegative table.
The mass added is at most
$2(|\mathbb E A{\bf1}_\theta|+|\mathbb E B{\bf1}_\theta|)$
by Fourier inversion of the one-variable margins. The enlarged
table is a nonnegative sum of permutation matrices. Indeed equal
positive margins give the matching condition on every subset of
rows by summing their mass, and one can subtract a positive
multiple of a matching until a new zero appears and repeat.

Every permutation of three roots is $v\mapsto sv$ or
$v\mapsto s\bar v$. The first kind contributes zero to the
product moment. In the absence of (5), each permutation of the
second kind uses a cell originally zero. The three such
permutations have disjoint supports, so the sum of their
coefficients is at most the added mass. The original table's
product moment therefore has modulus at most four times the added
mass. Summing in $\theta$ and using (6) gives
$|\mathbb E AB|<\eta$, contrary to $|\mathbb E AB|=|c_{abc}|$.
This proves (5).

## 3. Concentration on one component

Fix all the events above. Let
$$
               w=\sum_{i\in T}x_i b_i,\qquad \sum|x_i|^2=1
$$
be a ternary row. Projection of $w^2=\bar w$ gives
$$
 \bar x_i=x_i^2+\sum_{j\ne k} c_{ijk}x_jx_k .
 \tag{7}
$$
Here $i,j,k$ in the formula are restricted to $T$.
Write $z_i=\sum_{j,k}(M_0)_{ijk}x_j x_k$. Its norm is at most $\lambda$.
We can assume $w$ is not on a single row line.
For a singleton component the sum in (7) has no terms involving
$i$ as an input, so
$|x_i|(1-|x_i|)\le\lambda(1-|x_i|^2)$.
In particular $|x_i|<1/2$ for large $n$.

For a component $C$, put $a_C=\|x_C\|_2$ and
$w_C=\sum_{i\in C}x_i b_i$. We need the bound
$$
 a_C^2\le \sum_{i\in C}|x_i|^3
           +6\sum_{\{i,j,k\}\text{ edge in }C}|x_i x_j x_k|
           +a_C\|z_C\|_2
       \le\sqrt3\,a_C^3+a_C\|z_C\|_2 .                          \tag{8}
$$
The first inequality follows by multiplying (7) by $x_i$
and summing. For the second, color the vertices of the tree
with three colors, using all three on every triple. This is
possible by starting from one vertex and adjoining edges through
one old vertex at a time. Let $a,b,c$ be the coefficient norms
on the three colors. The sum of the absolute edge products is
at most $abc$. To see this, remove a leaf edge with free vertices
of weights $v,w$ in the last two colors. By induction the sum is
at most
$$
       a\sqrt{b^2-v^2}\sqrt{c^2-w^2}+avw\le abc .
$$
This includes the case of a single edge. Finally
$$
      a^3+b^3+c^3+6abc\le\sqrt3(a^2+b^2+c^2)^{3/2}.
$$
Indeed the left side is the mean of the cubes of the three
unnormalized Fourier coefficients of $(a,b,c)$. Bound by the
sum of absolute cubes and then by the cubed Euclidean norm,
using Parseval. For nonnegative entries of positive norm equality
requires $a=b=c$, since only one Fourier coefficient can be
nonzero and the constant coefficient is positive.

Call a component significant if $a_C>1/2$. There are at most
three and none is a singleton. By (8) the coefficient norm
outside the significant components satisfies
$$
                 \rho\le\lambda/(1-\sqrt3/2).                   \tag{9}
$$
Thus at least one occurs.

In each significant component a largest coefficient has modulus
at least $1/4-o(1)$. Indeed root its tree at any vertex. The
absolute edge product sum is at most
$\max_{i\in C}|x_i|\cdot a_C^2/2$ by bounding the two child
weights' product by half their sum of squares. Apply (8).

If exactly two significant components occur, take indices $i,j$
of largest coefficient in the respective components, with $e,f$
triples. Write $w'$ for the sum on these two components.
Since $\||w'|^2-1\|_1\le2\rho$, testing against
$b_i\bar b_j$ gives
$$
     |x_i x_j|\le 2\rho+(2e+2f+2)\eta/(e+f+1)^2=o(1),
$$
a contradiction. Indeed the pair $(i,j)$ in the expansion
of $|w'|^2$ is the main term. For other pairs, if the test
cancels all factors of one tree then orthogonality gives
zero. If both trees still occur use the two-tree test.
The sum of absolute coefficient products is at most $2e+2f+2$.

Suppose three significant components occur along a subsequence.
For each of them (8) gives
$a_C\ge (1-2\lambda)/\sqrt3$. Since the sum of their squared
norms is at most one, all three have
$a_C=1/\sqrt3+O(\lambda)$ and the total slack in (8) for each
is $O(\lambda)$. The three color norms therefore tend to $1/3$
by the equality case of the three-variable bound. Within each
color keep just the largest coefficient. The sum of squared
discarded coefficients is $O(\lambda)$, because in a color of
norm $a$ and largest modulus $v$ the slack at the step bounding
the sum of cubes by $a^3$ is at least $a^2(a-v)$.

Let $f_C$ be the resulting sum of three rows with their retained
coefficients. We have
$$
 \|f_C\|_\infty\le1+o(1),\qquad
 \mathbb E |f_C|^2\to1/3,\qquad
 \mathbb E f_C^3\to1/3 .                                       \tag{10}
$$
For the last assertion multiply (7) by $x_i$ and sum over $C$.
The contribution of small tensor entries on the entire selected
set is bounded in modulus by $\lambda$ after this multiplication,
and likewise for inputs restricted to $C$. Thus
$\mathbb E w_C^3=a_C^2+O(\lambda)$.
Replacing $w_C$ by $f_C$ changes this by $O(\sqrt\lambda)$.
Indeed the full selected triple tensor, including diagonal
terms, has uniformly bounded trilinear norm by (3), (8)'s
bound on the large cubic summed over components, and polarization.
Apply this to the difference of the two cubes.

It follows from (10) that $|f_C|^2$ is within $o(1)$ in mean
absolute difference of an indicator $I_C$, for example the
indicator of $|f_C|>1/2$. Indeed the mean of $|f_C|^3$ also
tends to $1/3$, so intermediate moduli contribute negligibly.
For distinct significant components the two-tree test gives
$$
                \mathbb E |f_C|^2 |f_{C'}|^2\to1/9 ,
$$
by expanding the two squares and using orthogonality within
each one. Thus $\mathbb E I_C I_{C'}\to1/9$.
But $w-\sum_C f_C$ tends to zero in $L^2$ by (9), and $|w|=1$.
On the set where all indicators vanish the sum of the three
functions tends to zero in $L^2$ restricted to this set, so this
set has measure $o(1)$. The sum of the three indicator means
tends to one, forcing every pairwise intersection to have measure
$o(1)$. This contradiction leaves one significant component.

## 4. Exact localization and pruning

Let $C$ be that one component and $y=w-w_C$, of norm $\rho$.
Project the identity $w^2=\bar w$ onto the conjugate rows in
$T\setminus C$. The right-hand side has norm $\rho$.
By (4), the term $w_C^2$ contributes at most
$$
        \eta(2+\sqrt{2e+1})\rho/(e+1) ,
$$
where $e$ is the number of triples in $C$, since
$\|(I-P_C)\bar w\|=\rho$ and
$\|w_C^2-w^2\|\le(1+\sqrt{2e+1})\rho$.
The term $2w_C y$ contributes at most $2\lambda\rho$ since
no large triple crosses components. The term $y^2$ contributes
at most $O(\rho^2)$ by the uniform trilinear bound just proved. In view of (9) the sum is less
than $\rho$ if $\rho>0$. Hence $w=w_C$ exactly.

Take a minimal connected subtree of triples covering all indices
with nonzero coefficients. If it has at least two triples, it
has two distinct leaf triples, each with two free vertices,
at least one of the two carrying a nonzero coefficient.
For example the two ends of a longest path in the incidence
tree give such triples, and minimality ensures the nonzero
condition.

For a leaf with free vertices $a,b$ and remaining vertex $c$
use (5), dividing $w$ by $b_c$. On the three columns so obtained
its values have the form
$$
               d+x_a v+s x_b\bar v,\qquad v\in\mu_3 ,
$$
with $d$ constant. The three values are ternary and not all equal.
If they are distinct, one of the two nonconstant Fourier
coefficients has modulus one and the other is zero.
If just two agree, both nonconstant coefficients have modulus
$1/\sqrt3$, by subtracting the repeated value before transforming.
Thus $|x_a|^2+|x_b|^2\ge2/3$. The two leaves have disjoint free
pairs, contradicting unit norm. The support is therefore on
one triple or on a single row.

## 5. Counting completions

By Section 4 of [the disjoint-triple theorem](critical-deletions.md),
a nonclosed triple contributes no new ternary lines.
A closed triple contributes six new lines in two orthogonal
bases, with no orthogonal pair across the three possible bases,
including the original one. Every new line has all three
coefficients nonzero, as also follows from the three-point
Fourier computation in Section 4 above applied to the repeated
value case.

Two new lines from distinct intersecting triples have nonzero
inner product, because their coefficient supports meet in
exactly one index. A new line also excludes all three original
lines of its triple from the basis. Thus triples contributing
new lines form a matching. On each selected triple a full
completion needs three lines, necessarily one of its two new
bases, since all other permitted lines are supported off that
triple. On all remaining vertices it must keep the original
lines. This proves (1) and the count of individual lines.

## 6. The first correction to the independent-triple count

In the full system of closed triples put $d_i$ for the degree
of vertex $i$ and
$$
                  W=\sum_i \binom{d_i}{2}.
$$
This counts unordered intersecting pairs of closed triples.
Suppose $t\sim c n^{2/5}$ for $c>0$ and $W/n^3\to\gamma$.
Let $Z$ be the number of these pairs selected, $L_0$ the number
of selected closed triples, and $N$ the number of completions.
Then
$$
 Z\ \Longrightarrow\ {\rm Poisson}(\gamma c^5),\qquad
               N=3^{L_0}(5/9)^Z
             \quad\text{with probability }1-o(1).               \tag{11}
$$
For the ternary Fourier matrices $\gamma=1/8$, since each
degree is $(n-1)/2$.

Indeed a tree of three closed triples has expected count
$O(n^4p^7)=o(1)$, and cycles are already excluded with high
probability. A two-edge component permits the empty matching
or either edge in two ways, giving five in place of nine.

For the Poisson assertion, each pair uses five vertices and
every two indices determine at most one closed triple.
The number of pairs containing $j=1,2,3,4,5$ prescribed distinct
vertices is respectively
$$
                     O(n^2),\ O(n),\ O(n),\ O(1),\ O(1).
$$
For two prescribed vertices on separate arms one can choose
the shared vertex and both triples are then determined. If they
are in one triple it is fixed and the other has $O(n)$ choices.
For four prescribed vertices, either the shared vertex is
specified, or two vertices in one arm determine it. These
arguments also give the other bounds. Two different pairs
cannot have the same five vertices. A third triple inside their
union would have to meet each old triple in at most one point,
which is impossible.

Thus for any fixed $r$, ordered lists of $r$ vertex-disjoint
pairs number $W^r+O_r(n^{3r-1})$, and each is selected with
probability $(t)_{5r}/(n)_{5r}$. Here $(t)_k$ is the falling
factorial. Their contribution to the factorial moment tends
to $(\gamma c^5)^r$. For lists containing an intersection
begin with two distinct intersecting pairs. Given the first,
the expected number of choices for the second is
$O(n^2p^4+np^3+np^2+p)=o(1)$ by the displayed counts.
Each further place in the list has bounded conditional expected
count, adding the possibilities $O(n^3p^5+1)$ for no shared or
no new vertices. This proves convergence of all factorial
moments and hence (11).
