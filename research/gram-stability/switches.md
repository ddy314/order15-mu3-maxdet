# Constructing and recognizing paired factors

The [one-sided rigidity result](rigidity.md) reduces the matching case
to a core $A$ commuting with a permutation that swaps consecutive pairs.
We give an inverse description. Two independent switches of a real
balanced weighing matrix produce all **18** matching classes at order
15. Applied to the repository's single weighing matrix at order 51, they
produce exactly **1,930** inequivalent matrices with

$$|\det H|^2=48^{25}54^{24}\cdot2604.$$

The latter count is for this construction. We do not know whether these
matrices maximize the order-51 determinant or exhaust its paired factors.

## 1. Split each pair into its sum and difference

Write $n=2v+1$ and use the normal form in [rigidity.md](rigidity.md).
Each cell of $A$ has the form
$\left(\begin{smallmatrix}x&y\\y&x\end{smallmatrix}\right)$.
Set $X_{ij}=x+y$, $Y_{ij}=(x-y)/(\omega-\omega^2)$.
The cell is specified uniquely by a phase $Z_{ij}\in\mu_3$ and
$W_{ij}\in\{0,1,-1\}$. The dictionary is

| $W_{ij}$ | $(x,y)/Z_{ij}$ | $(X_{ij},Y_{ij})/Z_{ij}$ |
|---:|---|---|
| 0 | $(1,1)$ | $(2,0)$ |
| 1 | $(\omega,\omega^2)$ | $(-1,1)$ |
| $-1$ | $(\omega^2,\omega)$ | $(-1,-1)$ |

Let $N$ indicate the zero entries of $W$. Thus $X=(3N-J)\circ Z$,
$Y=W\circ Z$, where $\circ$ denotes entrywise multiplication.
In the orthonormal sum and difference bases, $A$ acts by $X$ and
$(\omega-\omega^2)Y$. The conditions on the row Gram and border are
therefore equivalent to

$$
X{\bf1}=X^T{\bf1}=2{\bf1},\qquad
XX^*=(n+3)I-2J,\qquad YY^*=\frac{n-3}{3}I. \tag{1}
$$

Indeed $AA^*=nI+3P-J$ restricts to these two Gram identities. Conversely
(1) gives this same core Gram and the row sums, so the standard border
(last row ones, last column $\omega^2$ above the corner) works. Both
Gram identities also hold with the factors reversed, since $X$ commutes
with $J$ and both matrices are invertible. In particular the conditions
are symmetric under transposition of the cell array.

**Equivalence.** We use permutations and third-root scalings, with no
transpose or conjugation in the equivalence relation. The exceptional row
and column and the two pairings are intrinsic in the Gram supports.
Within this normalization the border forces all row scalings to be the
same and all column scalings their inverse. Thus only permutations of
pair rows and pair columns and swaps within pairs remain. Swaps negate
the corresponding row or column of $W$ while leaving $Z$ unchanged.
The conjugate family is disjoint since conjugation exchanges the two
distinct $\mu_3$-orbits of exceptional row links $\delta$ and
$\bar\delta$, where $\delta=1-\omega$.

## 2. Two independent switches

Let $s\ge1$, $n=18s-3$, $v=9s-2$ and $w=6s-2$. Start with a real
$BW(v,w)$ as in [§2 of the paper](../../paper/paper.tex). Thus $WW^T=wI$
and the zeros of $W$ form a symmetric $(v,3s,s)$ design $N$.
Taking $Z=J$ satisfies (1), by $NN^T=2sI+sJ$.

Choose a nonzero cell $(r,c)$ of $W$. Write $T$ for the zeros of row $r$
and $P_c$ for the zeros of column $c$. Choose $\alpha,\beta\in\mu_3$
independently. Take

$$
Z_{ij}=\alpha^{[i\ne r][j\in T]}
        \beta^{[i\in P_c][j\ne c]}. \tag{2}
$$

Square brackets here denote indicators. In particular each operation
multiplies whole cells by the indicated phase.

**Why the switches work.** In any solution of (1) with real row $r$ of
$X$, that row is $3{\bf1}_T^T-{\bf1}^T$. For $i\ne r$, the inner product
$-2$ with row $r$ and the row sum 2 give $\sum_{j\in T}X_{ij}=0$.
Multiplication by $\alpha$ on those positions therefore preserves row
sums and cross products with row $r$. Between any other two rows the
phases cancel. Column sums are also unchanged, since on $T$ the entry
of row $r$ is 2 and the other entries sum to zero. For $Y$, row $r$
vanishes on $T$, so its Gram is unchanged as well.

The dual operation works whenever column $c$ is real. Since $c\notin T$
and $r\notin P_c$, each operation preserves the other's real line.
The operations commute and can be inverted.

## 3. Counting the switched family for $s\ge2$

Let $R,C,F$ be the numbers of orbits of rows, columns and nonzero cells
under signed row and column permutations preserving $W$. Including
conjugation as a separate family, the number of classes obtained from
this $W$ by (2) is

$$2(1+2R+2C+4F). \tag{3}$$

Here are the details of recovering the marks from $Z$.

* With both switches trivial all phases are 1. With only $\alpha$ active
  there is one all-ones row and $w$ all-ones columns. The dual holds
  with only $\beta$ active. The nontrivial phase is visible directly.
* With both active the unique all-ones row and column are $r,c$.
  Outside $P_c$ and row $r$, the rows have $w$ ones and $3s$ entries
  $\alpha$. On $P_c$ there are at most $3s+1$ ones. Since
  $w>3s+1$ when $s\ge2$, this recovers $\alpha$ and dually $\beta$.

Hence equivalence forces the recovered marks to be in the same orbit
and preserves the phases. Conversely every automorphism transporting
the marks preserves (2) under this transport. Only an active switch
needs a mark, and a single mark can always be extended to a nonzero
cell. This proves (3).

### A short orbit certificate at order 51

Use the matrix **W25** in [bw25_16.json](../../outputs/bw25_16.json),
with indices starting at zero. For three distinct rows $i,j,k$ look at
the columns on which all three are nonzero. Group their sign triples up
to simultaneous negation, dropping empty groups. Equivalently, count
the multiplicities of the pairs $(W_{ia}W_{ja},W_{ia}W_{ka})$ over
these columns $a$. The unordered group sizes are invariant under signed
permutations, even under changes in the order of the three rows.

For each $i$, count among the $\binom{24}{2}$ choices of $\{j,k\}$
those with group sizes $(2,2,2)$ and those with sizes $(1,1,2,3)$,
in that order. Apply the same rule to columns. The table lists the
resulting equal-count classes on each side independently.

| Rows | Counts | Columns | Counts |
|---|---|---|---|
| 0 | (16, 18) | 0 | (9, 24) |
| 1,2 | (15, 20) | 1 | (6, 18) |
| 3,4 | (15, 23) | 2 | (17, 22) |
| 5,6 | (10, 21) | 3 | (11, 20) |
| 7,8 | (19, 25) | 4 | (11, 14) |
| 9 | (16, 20) | 5 | (15, 24) |
| 10 | (12, 18) | 6 | (11, 26) |
| 11 | (18, 18) | 7 | (7, 16) |
| 12 | (10, 16) | 8 | (17, 20) |
| 13 | (20, 20) | 9,11 | (11, 23) |
| 14 | (12, 16) | 10,12 | (12, 19) |
| 15,16 | (11, 25) | 13,15 | (6, 17) |
| 17,18 | (15, 19) | 14,16 | (11, 19) |
| 19,20 | (11, 24) | 17,19 | (13, 25) |
| 21 | (16, 16) | 18,20 | (11, 21) |
| 22 | (14, 22) | 21,23 | (10, 22) |
| 23,24 | (20, 25) | 22,24 | (12, 20) |

Every singleton is fixed. For each row doubleton and column doubleton
whose $2\times2$ absolute submatrix is a permutation matrix, the two
swaps must agree. These constraints give a 6-regular bipartite graph
on $8+8$ vertices. To check this directly, index doubletons by their
smaller members. Each row doubleton is adjacent to all column doubletons
**except** the two shown.

| Row doubletons | Missing column doubletons |
|---|---|
| 1, 23 | 9, 10 |
| 3, 19 | 21, 22 |
| 5, 15 | 13, 14 |
| 7, 17 | 17, 18 |

Any two left vertices share neighbours, so the graph is connected. Hence
the only possible underlying permutations are the identity and the
simultaneous swap of every doubleton. For a witness let $\rho,\sigma$
be those simultaneous row and column swaps. Directly in **W25**,

$$W_{ij}=u_i v_j W_{\rho(i),\sigma(j)},$$

where $u_i=1$ on $\{0,5,6,7,8,19,20\}$ and $-1$ elsewhere, and $v_j=1$
on $\{1\}\cup\{9,\ldots,24\}$ and $-1$ elsewhere. Thus $R=C=17$.
The singleton-by-singleton rectangle has 48 nonzero cells (row 0 has
none and the eight others have six each). Hence
$F=48+(25\cdot16-48)/2=224$. Formula (3) gives **1,930**.

## 4. Inverse theorem at order 15

At $s=1$ one can recover every factor of (1) without enumerating tables.
We show that the only freedom, up to equivalence, consists of the two
switch phases and conjugation.

### The Fano plane and the signs

Each row and column of $Y$ has four nonzeros. Two row supports intersect
in at least one point. Orthogonality excludes exactly one, and the
average intersection is $7\binom42/\binom72=2$. Thus all intersections
are two, and the same holds for columns. The zeros form the Fano plane.
Indeed each pair of points is on one line of size three. The three lines
through one point partition the six others into three pairs. Each
remaining line chooses one point from each pair and every pair of choices
must occur once. These four triples are the binary even-parity triples
up to relabelling. We may thus use the usual model with points and lines
indexed by nonzero vectors of $\mathbb F_2^3$, incident when their dot
product vanishes.

For rows $i,k$ the two products of $Y$-entries on their common support
cancel (conjugating the second row). Hence the signs of the products
are opposite and their third-root phases coincide. This makes $W$ a
real weighing matrix. Moreover the ratio $Z_{ij}/Z_{kj}$ is independent
of the shared support column $j$. Denote it by $d_{ik}$. For any three
nonconcurrent lines there is a point outside their union, so
$d_{ik}d_{kl}d_{li}=1$. For three concurrent lines, take a fourth line
missing their common point and multiply the three triangle identities
involving it. The same identity follows. Thus $d_{ik}=r_i/r_k$
by fixing a reference row, and

$$Z_{ij}=r_i c_j\qquad(N_{ij}=0) \tag{4}$$

for some third roots $r_i,c_j$. The same argument applies to the
entrywise quotient of any two real orthogonal signings on this support,
with values in $\{\pm1\}$. Their quotient factors as row and column
signs. This proves uniqueness of the signing up to swaps within pairs.
Existence is witnessed by $W_7$ in §2 of the paper.

### The two tags

Reduce the row sums of $X$ modulo 2. In the field
$\mathbb Z[\omega]/2\mathbb Z[\omega]\cong\mathbb F_4$, (4) gives
$\sum_{j:N_{ij}=0}c_j=0$. In a sum of four nonzero field elements,
this means every multiplicity is even. Each tag class of the $c_j$
therefore meets every line complement evenly. In the binary vector
model that says its vector sum is zero, by taking dot products with
all line indices.

The seven nonzero vectors sum to zero. A proper nonempty zero-sum
subset must have size 3 or 4, since sizes 1 and 2 and their complements
are excluded. A zero-sum triple is a line. Thus the tags are constant
or take a value $c_1$ on one line $T$ and another $c_0$ off it.
Dually, the $r_i$ are constant or take one value on the three lines
through a point and another on the four remaining lines.

### A split forces a real line

Suppose the $c_j$ split, and denote by $h$ the row of line $T$.
Write $b=c_1/c_0\ne1$ and $g_i=r_i c_0$. We show that $g_h=1$ and
row $h$ of $X$ is real.

The sum of the three incidence phases $Z_{hj}$ on $T$ is $1+2g_h$
by the row sum of $X$. Hence their multiset is $\{1,g_h,g_h\}$,
since sums of equal numbers of third roots determine multiplicities.
Suppose $g=g_h\ne1$ and let $x$ be the position of the phase 1.
Then row $h$ is $g(3{\bf1}_T^T-{\bf1}^T)+2(1-g)e_x^T$.
For every other row $i$, orthogonality in (1) in the form
$(XX^*)_{ih}=-2$ gives

$$3\sum_{j\in T}X_{ij}=2(1-g)(1+X_{ix}).$$

Take either of the two other lines through $x$. For it put $z=Z_{ix}$.
The left sum before multiplication by 3 is $2z-2g_i b$, so

$$(1+2g)z=1-g+3g_i b.$$

The left side has squared modulus 3. Among $u\in\mu_3$, only $u=g$
gives $|1-g+3u|^2=3$. Therefore $g_i b=g$ and $z=1$ for both lines.

Divide every entry of $X$ by $r_i c_j$ to form $U$. Its nonincidence
entries are $-1$. The two lines just found have the same row tag, so
their inner product in $U$ is still $-2$. At their common point $x$
the entries agree and contribute 4. The two points outside both lines
contribute 2. Each of the four other products has real part at least
$-2$, so all four equal $-2$. This forces all their nonshared incidence
entries in $U$ to be 2. Back in $X$, each of the two rows thus has
incidence phases $\{1,g_i,g_i\}$. But its row sum requires the sum of
these phases to be $1+g_i+g_i b$, impossible since $b\ne1$.
This proves the assertion. By transposition, a split of the $r_i$
forces a real column at its distinguished point.

### Undoing the switches

When both sides split, let $c$ be the distinguished point and $h$ the
distinguished line. If $c\in T$, any other row $i$ through $c$ has
$g_i=g_h=1$. Since column $c$ is real its entry there is 2, giving
$\sum_{j\in T}X_{ij}=2-2b\ne0$. This contradicts the zero sum on $T$
forced by real row $h$ in §2 above. Hence $W_{hc}\ne0$.

On nonincidences the tags are now exactly (2), with $\alpha=c_1/c_0$
and $\beta$ the analogous ratio of row tags. Indeed the product of the
two majority tags is 1 by the real distinguished line or column.
This also covers a single split by setting the unused phase to 1.
Undo the switches of §2. Every nonincidence phase is now 1, so the
row sums force all three incidence phases in every row to be 1 as well.

If neither side splits, every nonincidence phase is the same $g$.
Suppose $g\ne1$. Each line and each point has incidence phases
$\{1,g,g\}$ by the sums in (1). At a fixed point take the two lines
carrying phase $g$ there. In $U=X/g$ the same four-product argument
forces all their other incidence entries to be 2. Both lines would
have all three phases $g$, a contradiction. Thus $g=1$, which again
forces all phases to be 1.

### Counting

The linear group of the binary vector space is transitive on
nonincident line-point pairs. A point outside the kernel of a nonzero
linear functional completes a basis of that kernel to a basis of
the space. By uniqueness of the signing, every such incidence
automorphism lifts to a signed automorphism of $W$. Thus marks at
different locations yield equivalent matrices for fixed phases.

Conversely the ratios of the tags in (4) are intrinsic, since common
support intersections are nonempty. The multiplicities three and four
distinguish the two tag values whenever they split. Thus the two
switch phases are recovered separately, even if their product is 1.
There are exactly nine choices, doubled to **18** by conjugation.
This classifies the matching factors without a search. Using the
[paper's reduction](../../paper/paper.tex) from maximality to this
support still requires its separate global argument.

For comparison with [the stored representatives](../../outputs/extremizers_18.json),
start with class 0 in its stored order and mark its first cell, using
the first two rows and first two columns. Formula (2) with
$\alpha=\omega^a$, $\beta=\omega^b$, $a,b\in\{0,1,2\}$ gives
class $2a+6b$ entry for entry. Conjugation gives class $2a+6b+1$.
