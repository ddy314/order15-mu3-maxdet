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

## A sharp bound with an energy gap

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

## Bounds at all orders under the indicated hypotheses

| Hypotheses | Energy lower bound | Proof |
|---|---|---|
| Mixed, $3\mid n$, no $BH(n,3)$ | $15n/2-9\sqrt n-3$ | [A basis of short relations](degree-bound.md) |
| Pure, $n\equiv15\pmod{18}$ | $6n-18\sqrt{2n}$ | [Comparing two edges](pure-degree.md) |

Consequently, at $n\equiv15\pmod{18}$, without any design existence
assumption,

$$ \log\frac{D_3(n)}{n^{n/2}}\le-\frac{3}{n}+O(n^{-3/2}). $$

Indeed at these orders some prime congruent to two modulo three
has odd valuation in $n^n$, ruling out $BH(n,3)$ by the norm argument
in [§1 of the paper](../../paper/paper.tex). Both bounds imply
$Q\ge6n-18\sqrt{2n}$, and substitution in the determinant envelope
as in [§4 of the mixed proof](degree-bound.md) gives the assertion.
The corresponding bound in §4 of the paper is $-3/(2n)+O(n^{-3/2})$
for the logarithm of the absolute determinant ratio.

The mixed bound is sharp to first order whenever the paper's
$BW(9s-2,6s-2)$ construction exists at $n=18s-3$. In that class
the log ratio is then $-15/(4n)+O(n^{-3/2})$. The construction
assumption applies only to this matching lower estimate.

## Order 51

**Theorem.** For every ternary matrix of order 51,

$$
Q(H)\ge351,\qquad
0.93115<\frac{D_3(51)}{51^{51/2}}<0.945 .
$$

The lower estimate uses the [existing example](../../outputs/bw25_16.json)
with $Q=375$ and squared determinant $48^{25}54^{24}\cdot2604$.
The [paper, §4](../../paper/paper.tex) gives $Q\ge231$ and an upper
ratio of $0.9655$. Here is the proof of the improved bounds.

* **Mixed.** Up to energy 375, [the two-exception argument](two-exceptions.md)
  leaves one exceptional row and one exceptional column.
  [Replacing the corner](one-exception.md) forces a matching on at
  least one side, $Q=375$, and determinant at most that of the example.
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

This does not decide the exact determinant or the exact minimum energy.
Any strict determinant improvement by a mixed matrix requires $Q\ge378$,
since the squared modulus of each off-diagonal inner product is divisible
by three.
