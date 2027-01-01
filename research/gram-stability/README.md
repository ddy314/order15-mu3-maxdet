# Low-energy ternary Grams

Two observations extend the discussion in [the manuscript, §§2–4](../../paper/paper.tex).
The first restricts the colours of **any** sufficiently low-energy matrix. The
second gives a sharp energy gap near the bordered examples, with one exception
that the experiment exposed. Neither establishes a global minimizer of energy.
The [survey, §§5.2–5.3](https://arxiv.org/pdf/2610.27175v3) gives the broader
determinant and Butson context. The statements below concern third roots.

Write $G=HH^*$, $K=H^*H$ and $Q=\sum_{i<j}|G_{ij}|^2$ for an order-$n$
matrix over $\mu_3$. The same sum for $K$ gives $Q$. A colour is the sum of
exponents modulo three in a row or column. A side is pure if all its colours
agree.

## A global cut for mixed colours

**Claim.** Suppose $3\mid n$, $n\ge9$, and no $BH(n,3)$ exists. If either
side has more than one colour, then

$$Q\ge 6n-3.$$

Thus below 303 at order 51 one need only consider two pure sides. Combining
this claim with the pure case of §4 gives $Q\ge 9n/2$ for all matrices
under the same order and nonexistence assumptions.

### Completing two missing rows

Any $n-2$ mutually orthogonal ternary rows $X$ extend to a $BH(n,3)$.
Indeed $L=nI-X^*X$ is positive semidefinite of rank two with diagonal 2.
Its entries have modulus at most 2 and are congruent to $-1$ modulo
$1-\omega$. Among Eisenstein integers in that disk this leaves only
$-\mu_3$ and $2\mu_3$, by the norm $a^2-ab+b^2$.

Represent $L$ by vectors in $\mathbb C^2$. Those on the same line differ by
cube-root scalings. Choose one per line, then rescale so that all pairings
with the first are $-1$. For any two further representatives the remaining
pairing $z$ has modulus one. Their three-vector Gram determinant is
$2+2\operatorname{Re}z=0$, so $z=-1$. There are at most three lines
(the Gram on $k$ representatives is $3I_k-J_k$). Use as many of
$(1,1)$, $(\omega,\omega^2)$, $(\omega^2,\omega)$ as needed and undo the
scalings. This realizes $L=Z^*Z$ with two ternary rows. Appending $Z$ to $X$
completes the matrix.

### Reduction to one exception on each side

For colour sizes $x\ge y\ge z$ on a mixed side, different-colour pairs cost
at least 3 each, and nonorthogonal same-colour pairs at least 9 each
(§3.2). If $x\le n-3$, then $3\le x\le n-3$ gives
$Q\ge3x(n-x)\ge9(n-3)\ge6n-3$. If $x=n-2$, the completion argument
forces a nonorthogonal pair in that class, giving $Q\ge6(n-2)+9$.

For $x=n-1$, the colour congruence of §3.2 gives
$Q\equiv3(n-1)\equiv6\pmod9$, ruling out a pure opposite side. Thus we
can assume both sides have a single exception.

### Sparse dependencies among orthogonal columns

In the majority row support, join nonorthogonal pairs. Write $u$ for the
number of nonisolates, $c$ for their component count and $e$ for the number
of edges. Use primes on the column side and transpose conjugately if needed
so $u\ge u'$. Both supports contain edges by the completion argument.
We prove $e\ge n/3$, which suffices since $Q\ge3(n-1)+9e$.
If $u=n-1$, this follows from $2e\ge u$. Hence both sides have isolates.

Dephase the exceptional row $h$ and column $h'$ to ones. Let $Y$ consist of
the $r'=n-1-u'$ isolated majority columns of $H$, so $Y^*Y=nI$. For a
majority row $i$ and an isolated majority column $j$, $GH=HK$ gives

$$
\sum_{k\sim i}G_{ik}H_{kj}+G_{ih}=K_{h'j}.
$$

Taking $i$ isolated shows that the right side is a constant $b$. Therefore
each positive-degree row yields a relation among the rows of $Y$ supported
on its neighbours and $h$, with coefficients $G_{ik}$ at each neighbour
and $G_{ih}-b$ at $h$.

The orthogonal projection $P=I-YY^*/n$ has diagonal $(u'+1)/n$.
If $s$ independent relations are supported on a set $F$, their conjugates
span an $s$-dimensional subspace of the image of $P$ there. Thus
$\operatorname{tr}P_{FF}=|F|(u'+1)/n\ge s$.
For minimum positive degree $d$ this yields

$$ (d+1)(u'+1)\ge n. $$

Applying the same argument to all nonisolates and $h$ gives
$(u+1)(u'+1)\ge2cn$. Indeed the coefficient matrix on the nonisolates
has one nonzero trace-zero Hermitian block per component, each of rank at
least two. This recovers the component estimate in §4.

* If $d=1$, then $u+1\ge n/2$ and
  $e\ge u-c\ge u-(u+1)^2/(2n)\ge3n/8-1$ by monotonicity. This exceeds
  $n/3-1$, as required by integrality.
* If $d\ge2$, then $e\ge u\ge3$. When $u<n/3-1$, the degree inequality gives
  $e\ge u(n/(u+1)-1)/2$. Subtracting $n/3-1$ from the latter expression
  gives $(u-2)(n-3(u+1))/(6(u+1))>0$.
  For $u\ge n/3-1$ the only possible failure is $e=u=n/3-1$.
  All nonisolates then have degree two and $u'=u$. Adjacent vertices
  have distinct neighbour sets, hence yield two independent relations.
  Their supports together use at most five rows including $h$, which would
  require $5/3\ge2$ by the projection estimate. This finishes the proof.

## A local gap around the bordered matrices

Use the normalization in §§2 and 3.8, allowing conjugation. The last row is
ones, the last column above the corner is $\omega^2$, and the core has row
and column sums 2. In each Gram, ordinary vertices come in pairs with
inner product 3, different pairs are orthogonal, and the exceptional links
have squared modulus 3. Assume $n\ge15$.

**Claim.** Changing one or two distinct entries increases $Q$ by at least
$3(n-6)$, except for one single change of the bottom-right corner, which
preserves both $Q$ and $|\det H|$.

For corner value $z\in\mu_3$ the row links are $2+\omega^2\bar z$. At
$z=1,\omega,\omega^2$ their squared moduli are $3,3,9$ respectively.
The first two Grams are unitarily similar by rephasing the exceptional
coordinate. The column links have the same moduli.

For any other single edit use an ordinary row, transposing if necessary.
The $n-1$ changes to inner products have squared modulus 3 each. In
expanding their squared norms, the linear term for the partner is at least
$-9$ since its original inner product is 3 and the real parts of cube roots
span an interval of length $3/2$. The exceptional link contributes at least
$-6$ by Cauchy–Schwarz. This gives $3(n-1)-9-6=3(n-6)$, also after
the neutral corner change.

For two edits avoiding the corner, add their single costs. In distinct rows
and columns only the pair of edited rows needs a correction, bounded below
by $-6$. For edits in row $i$ at $a,b$ with entry changes $p,q$, the
correction is

$$
2\operatorname{Re}\left(p\bar q\sum_{j\ne i}\bar H_{ja}H_{jb}\right)
\ge -6(3+1).
$$

Here the full column inner product has modulus at most 3. Transpose for a
shared column. Thus the increase is at least $6(n-6)-24\ge3(n-6)$.
For an edit at the corner and one elsewhere, the neutral corner was handled
above. The other corner edit alone costs $6(n-1)$, so the same correction
bounds suffice.

### Exact test

Run from the repository root with Python 3 and assertions enabled.

~~~sh
python research/gram-stability/probe.py
~~~

The script reads [all 18 representatives](../../outputs/extremizers_18.json)
and [the order-51 construction](../../outputs/bw25_16.json). It uses the
repository's Eisenstein integer arithmetic, recomputes the neutral
determinant by Bareiss elimination, and checks $2n^2$ single edits and
$4\binom{n^2}{2}$ double edits per input. A direct Gram calculation checks
the minimum in each double-edit pass and all costs on a small test input.

| Input class IDs | Initial $Q$ | Neutral single edits | Minimum two-edit increase | Number attaining it per input |
|---|---:|---:|---:|---:|
| 0, 1 | 105 | 1 | 27 | 84 |
| 2–7, 10–15 | 105 | 1 | 27 | 60 |
| 8, 9, 16, 17 | 105 | 1 | 27 | 48 |
| $H_{51}$ | 375 | 1 | 135 | 900 |

The least positive single-edit increase also equals $3(n-6)$ in every
case. The double-edit count distinguishes classes 8 and 10 despite their
equal automorphism orders. The next question is how far this gap extends
before a different representative of equal or smaller energy appears.
Local isolation up to a neutral edit gives no global determinant bound.
