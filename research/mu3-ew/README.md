# Two-sided bounds for ternary determinants

Let $H$ have entries in $\mu_3=\{1,\omega,\omega^2\}$,
$\omega=\exp(2\pi i/3)$, and put

$$
G=HH^*,\qquad K=H^*H,\qquad
Q(H)=\sum_{i<j}|G_{ij}|^2=\tfrac12\|G-nI\|_F^2 .
$$

Write $D_3(n)$ for the maximum of $|\det H|$. A colour is the exponent
sum of a row or column modulo three. A matrix is called mixed here if
either side has more than one colour. It is pure otherwise.

The real partition bounds in [the survey, §5.2](https://arxiv.org/pdf/2610.27175v3#page=11)
suggest partitioning by compulsory inner products. Over third roots,
different colours force a nonzero inner product. A single colour makes
that test silent. We instead use the two Gram matrices simultaneously.
An isolated column gives a linear relation, and a small spectral component
can force a vector of prescribed shape in every component on the other side.

## Orders coprime to three

[The continuous bound](ehlich.md) allows arbitrary complex
off-diagonal entries equal to $-1$ or of modulus at least two,
with diagonal $n$ and positive semidefiniteness. The unique
maximizing pattern up to permutation has three balanced groups
for $5\le n\le24$ and four from 25. Projecting each Gram vector
onto all the others forces every large entry to link two
identical sets of neighbours. In the ternary specialization
$n\equiv2\bmod3$ this recovers the upper bound of
[Munemasa and Núñez Ponasso](https://arxiv.org/pdf/2611.27591).

Ternary equality at $n\ge26$ in this residue class requires
$n=4s$. On the four block constants the required action can be
constructed exactly when both $3s-2$ and $7s-2$ are Eisenstein
norms. On the sum-zero spaces the [lattice criterion](four-discriminant.md)
replaces the alphabet constraint by a specified action on a
finite quotient. This is an equivalence, leaving full attainment
open in that range.

For $n\equiv1\bmod3$ a [four-circulant example](barba-22.md)
attains the ternary Barba bound at order 22. Its row Gram is
$21I+J$, so $D_3(22)^2=43\cdot21^{21}$. The certificate
uses the counts of the three phase differences at each shift.

## Stability and a gap below equality

For the continuous problem, [the inverse theorem](ehlich-stability.md)
shows that approaching $1029/(256e^2)$ in $\det G/n^n$ is equivalent
to approaching a balanced four-block matrix to within $o(n)$
in Frobenius norm. The proof varies the proportions of replicated
vectors and the entries of a small random sample of pairs.

Write $g=\log(F_4/\det G)$ for the actual finite-order gap.
The [quantitative result](ehlich-modulus.md) bounds the distance
by $O(n\sqrt g)$ if the four sizes can vary and by $O(ng^{1/4})$
for balanced sizes. Both exponents are sharp in the continuous
class. For ternary factors we have both row and column partitions,
and the relation $GH=HK$ excludes sparse errors on the two sides.

In fact for each $n\ge26$ let $B_n$ be the squared determinant
bound for its residue class, respectively $n^n$,
$(2n-1)(n-1)^{n-1}$ and $F_4$ for residues $0,1,2$.
The [isolation theorem](ehlich-isolation.md) gives an absolute
$c>0$ such that
$$
           |\det H|^2=B_n
        \quad\text{or}\quad |\det H|^2\le e^{-c/n}B_n .
$$
The order of this gap is sharp. At $n=12q^2+2$ for $q=3^a\ge27$
the optimal logarithmic gap is $\Theta(1/n)$.
At any exact factor a single change of entry gives gap
$3/n+O(n^{-3/2})$.

## Determinant bounds from the individual row energies

For a positive semidefinite Hermitian matrix $M$ of order $v$
with diagonal one, let $0<a<1$ be a lower bound for the
moduli of the nonzero off-diagonal entries. Set
$d_i=\sum_{j\ne i}|M_{ij}|^2/a^2$. Then the
[weighted degree theorem](cliques.md) gives
$$
 \det M\le\prod_i ((1+a d_i)(1-a)^{d_i})^{1/(d_i+1)} .
$$
Equality forces disjoint cliques with all edges equal to $a$
after diagonal unitary conjugation. The proof bounds each
diagonal entry of an inverse by testing on neighbouring
vertices. It gives a quantitative loss for extra modulus,
open paths of length two and inconsistent phases. If each
row has at least $d$ nonorthogonal partners, we may replace
every $d_i$ by $d$, with equality requiring all clique sizes
to be $d+1$.

In particular if $3\mid n$, $n\ge6$, the rows have one
colour and every row has at least two nonorthogonal partners,
$$
 Q\ge9n,\qquad |\det H|^2\le ((n+6)(n-3)^2)^{n/3}.
$$
Both bounds are attained together at $n=3(p^{2a}+1)$ for
every prime $p\equiv5\bmod6$ and integer $a\ge1$.
The [construction](positive-triangles.md) realizes the two
eigenvalues on the constant and nonconstant directions of
the triangles by quadratic and cubic characters.

## An upper bound and its inverse construction

**Theorem.** At all sufficiently large $n\equiv15\pmod{18}$, put
$k=(n+3)/3$ and $t=(n-6)/9$. Every ternary $H$ satisfies

$$
 Q(H)\ge6n-9,\qquad
 |\det H|^2\le (n^2-9)^k\big((n+3)^2(n-6)\big)^t .
$$

Equality in one bound implies equality in both. On each side,
after third-root scalings and permutations, the Gram matrix minus
$nI$ must consist of $k$ pairs with entry $3$ and $t$ triangles
with entries $-3$. Equality requires $n\equiv87\pmod{108}$, and
the [factorization criterion](triangle-factors.md) reduces its
attainment to two independent construction problems. Existence
at the remaining orders is open in this argument.

Here is how the proof fits together.

* In the mixed case the [bound from short relations](degree-bound.md)
  gives $Q\ge(15/2-o(1))n$.
* For a pure matrix with a row or column orthogonal to all the others
  on that side, the [gap theorem](isolate-gap.md) gives
  $Q\ge(6+\delta)n$ for an absolute $\delta>0$. Its key step is
  to compare the signs of two edges on opposite sides. This forces
  an exact polynomial identity on the graph of proportional rows.
* Both estimates imply strictness for the determinant too.
  Indeed, writing $L=-\log(|\det H|^2/n^n)$, the
  [moment inequality](third-moment.md) gives
  $L\ge(Q/n^2)/(1+2\sqrt{2Q}/(3n))$ by the spectral bound on the
  third moment. This is increasing in $Q$, whereas the reference
  squared determinant has loss $6/n-3/n^2+O(n^{-3})$ by direct
  expansion. Singular matrices already give strictness.
* In the remaining pure case, [the argument with triples](triangles.md)
  proves both inequalities and determines the equality pattern.

In particular

$$ \log\frac{D_3(n)}{n^{n/2}}\le-\frac3n+\frac{3}{2n^2}+O(n^{-3}). $$

The theorem has no explicit threshold, because the proof with isolates
uses subsequences. The finite estimates below do not depend on it.

## A sharp mixed-colour bound with an energy gap

Suppose $n$ is odd, $3\mid n$, and $n$ is not a norm from
$\mathbb Q(\omega)$. This includes all $n\equiv15\pmod{18}$.
Put $v=(n-1)/2$ and

$$
Q_*=\tfrac{15}{2}(n-1),\qquad
B_*^2=(n-3)^v(n+3)^{v-1}(n^2+3).
$$

**Mixed-colour theorem.** At every such order $n\ge10^6$,
every mixed matrix either has the paired form of
[the construction](../../paper/paper.tex) at the level of its Grams,
with $Q=Q_*$ and $|\det H|^2=B_*^2$, or satisfies both

$$
Q>Q_*+0.03n,\qquad |\det H|^2<B_*^2\exp(-0.005/n).
$$

The [rigidity proof](mixed-rigidity.md) changes one corner so that
the exceptional links disappear to first order. Near equality then
forces the two perturbations to have bipartite supports apart from a
possible loop. A [norm obstruction on the kernels](kernel.md) forces
the loop. This recovers the entire paired normal form without assuming
it exists at the order in question. The [constants](mixed-constants.md)
are conservative. The other results below do not need this threshold.

## Which pure matrices could improve on the paired construction?

For sufficiently large $n\equiv15\bmod18$, suppose $H$ is pure
and **neither** support has an isolate. Then the
[comparison theorem](challengers.md) gives
$$
 |\det H|\ge B_*
 \quad\Longleftrightarrow\quad Q\le Q_*
 \quad\Longleftrightarrow\quad Q\le Q_*-24.
$$
Whenever these hold, $|\det H|>B_*$ strictly. On both sides the
only components are pairs, triangles and hexagons. Without
hexagons one must solve precisely the [factorization problem
above](triangle-factors.md). Otherwise there are at least
$(n-6)/27$ hexagons on each side.

In either case at least one of $n-6,n+6$ must be an Eisenstein norm.
Thus on infinite progressions the only possible improvements on
the paired benchmark must be pure and have isolates. This is a
comparison with a number, independent of existence of a paired
construction. The proof uses polynomial expressions in both Gram
matrices to separate the components that have to carry each
eigenspace.

## Bounds at all orders under the indicated hypotheses

| Hypotheses | Energy lower bound | Proof |
|---|---|---|
| Mixed, $3\mid n$, no $BH(n,3)$ | $15n/2-9\sqrt n-3$ | [A basis of short relations](degree-bound.md) |
| Pure, $3\mid n$, $n$ odd and not a norm from $\mathbb Q(\omega)$ | $6n-18\sqrt{2n}$ | [Comparing two edges](pure-degree.md) |

Consequently, at every odd multiple of three that is not an
Eisenstein norm, without any design existence assumption,

$$ \log\frac{D_3(n)}{n^{n/2}}\le-\frac{3}{n}+O(n^{-3/2}). $$

Indeed a ternary Hadamard matrix at odd order would make $n^n$,
and hence $n$, a norm. This includes the obstruction
at $n\equiv15\bmod18$ in [§1 of the paper](../../paper/paper.tex)
and also allows arbitrarily many factors of three. Both bounds imply
$Q\ge6n-18\sqrt{2n}$, and substitution in the determinant envelope
as in [§4 of the mixed proof](degree-bound.md) gives the assertion.
The corresponding bound in §4 of the paper is $-3/(2n)+O(n^{-3/2})$
for the logarithm of the absolute determinant ratio.

The mixed bound is sharp to first order whenever the paper's
$BW(9s-2,6s-2)$ construction exists at $n=18s-3$. In that class
the log ratio is then $-15/(4n)+O(n^{-3/2})$. The construction
assumption applies only to this matching lower estimate.

## When the Hadamard bound is attainable

The [second determinant theorem](low-energy.md) goes in the
opposite direction. At **every** order $n\ge3$ admitting a
$BH(n,3)$, the second largest distinct determinant modulus is
$$
 n^{n/2}\sqrt{1-3(n-1)/n^2}.
$$
For $n\ge6$ the entire equality class consists of single-entry
changes of ternary Hadamard matrices. The proof uses the two
colour partitions to recover $n-1$ orthogonal rows or columns.

There is a wider recovery theorem for $3\mid n$, $n\ge10^4$.
Mixed matrices with $Q<15n/2-9\sqrt n-3$ are precisely the
one- and two-entry changes. In the pure case $Q>0$ implies
$Q\ge9n/2$, and below $6n-18\sqrt{2n}$ all nontrivial Gram
components are complete bipartite with the same product of
part sizes. These implications require no existence hypothesis.

## Order 51

There is a complementary bound on orthogonal subsets. At this
order at most **45** ternary rows can be mutually orthogonal.
The [volume proof](partial-volume.md) works at every odd
multiple $n$ of three. Let $P(n)$ be the product of the primes
$p\equiv2\bmod3$ occurring to odd order in $n$. A family of
$n-k$ orthogonal rows, $k\ge1$, requires $3^{k-1}P(n)\le k^k$.
For $3\nmid k$ the [connected volume theorem](connected-volume.md)
improves $k^k$ to $(k+1)^{k-1}$, giving $6^4$ at $k=5$ and
excluding $P(n)\ge17$. It characterizes regular simplex lines
by equality. For complementary frames within three percent of
the bound it also forces exact equality and identifies every
possible completion.

**Theorem.** For every ternary matrix of order 51,

$$
Q(H)\ge351,\qquad
0.93115<\frac{D_3(51)}{51^{51/2}}<0.945 .
$$

The lower estimate uses the [existing example](../../outputs/bw25_16.json)
with $Q=375$ and squared determinant $48^{25}54^{24}\cdot2604$.
The [paper, §4](../../paper/paper.tex) gives $Q\ge231$ and an upper
ratio of $0.9655$. Here is the proof of the improved bounds.

* **Mixed.** In this class both extrema are exact, $Q\ge375$ and
  $|\det H|^2\le48^{25}54^{24}\cdot2604$. Under either $Q\le375$
  or a determinant at least as large as the example, the
  [projection theorem](two-exceptions.md) leaves one exceptional
  row and one exceptional column. The [corner argument](one-exception.md)
  forces a matching on at least one side and proves both inequalities.
  The determinant conclusion has no energy hypothesis.
* **Pure.** Write $G=51I+3T$, $K=51I+3S$ with zero-diagonal Hermitian
  Eisenstein matrices. Join vertices at nonzero entries. Suppose
  $Q<351$. The two graphs each have total edge weight $Q/9\le38$.
  If neither has an isolate, the [pair and cycle argument](no-isolates.md)
  gives a contradiction. An isolate on one side forbids a leaf on the
  other, by $TH=HS$ and the absence of zero entries in $H$. That other
  side must then also have an isolate, since minimum degree two on all
  51 vertices would cost at least 51. The [isolated-column argument](isolates.md)
  forces at most 25 active vertices on each side. The [short-relation
  argument](small-support.md) excludes this last possibility. It is
  the longest step and is independent of the general-order estimates.
* **Determinant.** The [third-moment inequality](third-moment.md)
  turns the energy and support bounds into the upper ratio above.
  It counts triangles using the two endpoints of each edge.

Any strict improvement over the example in either objective would
therefore have to be pure on both sides. The global extrema remain open.
