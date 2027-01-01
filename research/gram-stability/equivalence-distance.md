# Preserving distances after minimizing over equivalences

For ternary matrices of order $n$ use the following distances.

* $d$ counts unequal entries with all labels fixed.
* $d_R$ minimizes this count over row permutations and row scalings
  of the second matrix by third roots.
* $d_E$ minimizes over row **and** column permutations and third-root
  scalings. This is the distance on the equivalence classes of the
  repository. Conjugation and transposition are separate operations.

**Theorem.** Let $\mathcal F$ be any nonempty finite family in
$\mathrm{BH}(n,3)$. For every sufficiently large power $L$ of three
one can assign to each $X\in\mathcal F$ a ternary Hadamard matrix
$\widetilde X$ of order $Ln$ such that simultaneously
$$
 d_E(\widetilde X,\widetilde Y)=L d(X,Y)
 \qquad (X,Y\in\mathcal F). \tag{1}
$$
In particular, even two different presentations of the same
matrix lift to inequivalent matrices.

Consequently, over all orders the sets of positive normalized
distances for $d_E$ and $d$ coincide **exactly**. One inclusion
follows from choosing minimizing representatives. The other is
(1). In particular the [simultaneous approximation theorem](exact-lift.md)
applies to equivalence classes as well. At all sufficiently large
powers of three, the first two positive distances on equivalence
classes are exactly $n$ and $4n/3$. Use the two changes of the
order-three Fourier matrix in the [second distance theorem](second-distance.md)
as inputs to (1), and apply its lower bounds to minimizing
representatives.

The proof uses two different enlargements. In the first, fixed
column positions make each original row its own best match. In
the second, ratios of columns identify groups of columns even
after a small fraction of the entries has changed. Independent
choices on the other rows prevent a relabelling of these groups.

## 1. Making the given row matches optimal

Write $\omega=e^{2\pi i/3}$. Fix $X_0\in\mathcal F$ and take
$p=9$. For $X\in\mathcal F$, use $X_0$ in every column group
except one, where we use $X$. More precisely, for $a,b\in\mathbb F_3^2$
put
$$
 U_X[(a,i),(b,j)]=\omega^{a\cdot b}(X_b)_{ij},
 \qquad X_b=\begin{cases}X&b=0,\\ X_0&b\ne0.\end{cases}
$$
Orthogonality of the columns follows by summing first over $a$.
The distance between two such arrays is $p\,d(X,Y)$, and
corresponding rows differ in at most $n$ positions. Any two distinct
rows of a ternary Hadamard matrix, even after scaling one, differ
in exactly two thirds of the positions by orthogonality. A nontrivial
rescaling of the same row changes every position. Therefore by the
triangle inequality no other row match or scaling improves any
of our row comparisons. We have
$$
 d_R(U_X,U_Y)=p\,d(X,Y). \tag{2}
$$

## 2. A second array and two properties of its columns

Now take an arbitrary fixed finite family of ternary Hadamard
matrices of order $N>3$, for instance the matrices in (2).
Let $G=\mathbb F_3^r$, $D=3^r$ and $M=ND$. Write
$\chi_a(b)=\omega^{a\cdot b}$. For each $a\ne0$ choose a matrix
$H_a$ of order $N$ by independently applying a uniform column
permutation and independent uniform third-root column phases to
a fixed ternary Hadamard matrix. These choices are common to the
whole family. For input $U$ set $H_0=U$ and form
$$
 Z_U[(a,i),(j,b)]=H_a[i,j]\chi_a(b).
$$
Orthogonality of the rows follows by summing first over $b$.
In particular $d_E(Z_U,Z_V)\le D d_R(U,V)$ by aligning just the
rows with $a=0$. We will prove equality for a suitable choice of
the common matrices and all sufficiently large $D$.

For column vectors, take ratios entry by entry. Call two vectors
close up to phase if they agree on more than $2M/3$ positions
after some third-root scaling. A column ratio of $Z_U$ has form
$$
 R_{jk,d}(a,i)=\frac{H_a[i,j]}{H_a[i,k]}\chi_a(d),\qquad d\in G.
$$
When $j=k$ this is just the character vector indexed by $d$,
independent of $j$. Identify these repeated expressions.
All other expressions keep their ordered indices $j,k,d$.

**Separation.** We can require that in each $Z_U$ no two distinct
expressions be close up to phase.

Indeed, for identical ordered pairs with different $d$, or two
different character vectors, the agreement fraction is one third.
For any other two distinct expressions their quotient at each
$a\ne0$ contains a nontrivial uniform random column phase. This
also holds for reversed ordered pairs, since two is nonzero modulo
three. For a given scaling let $f_a$ be the fraction of agreeing
entries among the $N$ rows at $a$. For $a\ne0$ these variables
are independent in $[0,1]$ with expectation $1/3$. As
$2^x\le1+x$ there, the probability of more than $2M/3$
agreements is at most
$$
 2^{1-2D/3}(4/3)^{D-1}.
$$
This follows by bounding $f_0$ by one and taking the expectation
of $2^{\sum f_a}$. There are only $O_N(D^2)$ comparisons per
matrix including the scalings. Thus separation holds simultaneously
with probability tending to one.

**Relabelling.** Let $\phi$ be any affine permutation of $G$,
$\pi$ any permutation of the $N$ columns, $\gamma_j\in\mu_3$,
$t_j\in G$. Call an index $a$ successful if $a,\phi(a)$ are
nonzero and $H_a$ agrees up to row permutations and scalings with
the matrix having columns
$$
 \gamma_j\chi_{\phi(a)}(t_j)\,H_{\phi(a)}[:,\pi(j)]
 \qquad (1\le j\le N). \tag{3}
$$
We can require that success at all but $3N^2+2$ indices implies
$\phi$ and $\pi$ are the identity and all $\gamma_j$ agree.

To prove this, consider the set of row lines of a ternary Hadamard
matrix. A diagonal column scaling which is nonidentity on only
one or two columns cannot preserve this set. Indeed a row can
neither become proportional to a different row, by the distance
$2N/3>2$, nor remain proportional to itself.

For fixed parameters violating the required conclusion we have
linearly many independent tests, each with success probability
at most $1/2$, for the following reasons.

* If $\phi$ is nonidentity, at most $D/3$ indices are fixed.
  From the directed edges $a\to\phi(a)$ avoiding zero and loops
  we may greedily choose at least $(2D/3-2)/3$ disjoint edges.
  Selecting one removes at most three. On each edge, vary one
  random column phase of $H_a$ while fixing all other data.
  At most one of the three choices can work, by the observation
  about row lines.
* If $\phi$ is identity but $\pi$ moves $j$, vary the random
  phase on column $j$ of $H_a$. Two successful choices would
  give a scaling preserving a set of row lines nontrivially on
  just $j,\pi^{-1}(j)$. Again success has probability at most
  $1/3$, independently at all nonzero $a$.
* If both permutations are identity but the $\gamma_j$ are
  not all equal, the vector of multipliers in (3) is nonconstant
  at at least $2D/3$ indices, by comparing two unequal phases.
  At each such nonzero index, interchange two columns with
  different multipliers in the random column permutation.
  The two outcomes cannot both work, since the two diagonal
  actions on the original row lines would differ on exactly
  those columns. Thus the probability is at most $1/2$.

In each case the chance of at most $3N^2+2$ failures is
exponentially small in $D$ by summing over the possible exceptional
sets, whose number is polynomial in $D$ for fixed $N$. There are at
most $3^{r^2+r} N!3^N D^N$ parameter choices. Its logarithm is
$o(D)$. Both requirements therefore hold for some common choice
of the $H_a$ for every sufficiently large $r$.

## 3. Recovering the column groups

Compare $Z_U$ with $Z_V$ after a minimizing permutation and scaling
on both sides of $Z_V$. There are at most $DN^2$ errors. A column
is good if it has fewer than $M/16$ errors. Write $B\le16N$ for
the number of other columns. Take $D$ sufficiently large compared
with $N$ throughout.

For $d\ne0$, in $Z_U$ there are $ND$ ordered pairs of columns
$((j,b+d),(j,b))$ with common ratio $\chi_a(d)$. At least $ND-2B$
pairs have two good columns. Their images in $Z_V$ all use the
same ratio expression. Indeed the row permutation is common, row
scalings cancel and the ratios of any two images agree up to phase
outside four sets of fewer than $M/16$ errors. Apply separation.
The quotients of their column scalings must also agree since
different phases disagree everywhere on identical nonzero entries.

A ratio with distinct first indices occurs on just $D$ ordered
pairs. Since $ND-2B>D$, the common expression must be a character.
Thus good columns in group $j$ map to one group $\pi(j)$, with
second-index differences depending only on $d$. Each group contains
more than $D/2$ good columns, so $\pi$ is a permutation.

The map on differences is additive and that on phase quotients
multiplicative. For arbitrary $d,e$ take three good columns in one
group with indices $b,b+d,b+d+e$, possible since $D>3B$. Use zero
and one respectively for the difference and quotient of a column
with itself. Injectivity on columns gives trivial kernel for the
additive map. Thus on good columns the image and scaling are
$$
 (j,b)\longmapsto(\pi(j),Ab+t_j),\qquad
 \gamma_j\chi_c(b), \tag{4}
$$
with $A$ invertible linear, $t_j,c\in G$, $\gamma_j\in\mu_3$.

For a row at $a$ matched to a row at $a'$, the characters
agree only if $a=A^{\mathsf T}a'+c$, or $a'=\phi(a)$ for an
affine permutation $\phi$. An incompatible match costs at least
$2ND/3-B$ errors since the character ratio is balanced in each
group. If all $N$ row matches at $a$ are compatible, they give
a bijection with the rows at $\phi(a)$. After cancellation of
characters, a failure of (3) at nonzero $a,\phi(a)$ then costs
at least $D-B$ errors from one group of good columns in one row.
Thus every failed index apart from the two possible zero indices
costs at least $D/2$ errors. At most $2N^2+2$ indices fail.
By the relabelling property, $\phi$ and $\pi$ are identity and
the $\gamma_j$ agree.

## 4. Exact recovery of the distance

At $a=0$, compatible row matches now compare $U$ with $V$
directly up to row phases, with each column repeated $D$ times
apart from the $B$ exceptions. Complete these matches to an
arbitrary bijection of their $N$ rows. Each new match can be
scaled to cost at most $2N/3$ differences, by choosing the most
frequent phase ratio. An actual incompatible match on the good
columns already costs at least $2ND/3-B$ errors. Thus on these
$N$ rows and the good columns we have at least
$D d_R(U,V)-NB$ errors.

Each bad column contributes at least $M/16$ further errors
since we have not counted any of its entries. As $M/16>N$,
the total is at least $D d_R(U,V)$. The reverse inequality was
obtained at construction. Applying this equality to (2) proves
(1) with $L=pD$.
