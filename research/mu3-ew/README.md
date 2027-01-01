# An Ehlich–Wojtas type cut for order 51 over the third roots

**Proposed bound.** For every $51\times51$ matrix $H$ over $\mu_3$,

$$
Q=\sum_{i<j}|(HH^*)_{ij}|^2\ \ge 252,\qquad
|\det H|/51^{51/2}<0.96271.
$$

This is a pilot for a ternary analogue of the real partition argument in
[the survey, §5.2](https://arxiv.org/pdf/2610.27175v3#page=11). It uses
[the manuscript, §§3–4](../../paper/paper.tex), where the estimates at
51 are 231 and 0.9655. In the real problem parity forces correlations
within classes. Here different colours force correlations **between**
classes. The key extra test for a single colour is to compare the
supports on both sides. This does not show that $H_{51}$ is optimal.

## A projection test

Set $n=51$, $G=HH^*$ and $K=H^*H$. Suppose $Q<252$. The same energy
bound holds for $K$. A $BH(51,3)$ is impossible since $17$ has odd
valuation in $51^{51}$, whereas in a nonzero Eisenstein norm its
valuation is even ($x^2+x+1$ has no root modulo 17).

If $Y$ consists of $r$ mutually orthogonal columns of $H$, then
$P=I-YY^*/n$ is an orthogonal projection with diagonal $(n-r)/n$.
Any $s$ independent vectors in its image supported on a common set $U$
satisfy

$$
s\le\operatorname{tr}P_{UU}=|U|(n-r)/n.
$$

Indeed the projection onto their span is dominated by $P$. In particular
this applies to conjugate transposes of relations among the rows of $Y$.

## Mixed colours

Colour rows and columns by their exponent sums modulo three. If the largest
class on a mixed side has size $x\le49$, then $17\le x\le49$ and the colour
lemma gives $Q\ge3x(51-x)\ge294$. A class of size 50 gives
$Q\equiv6\bmod9$, so the opposite side cannot be pure and must also have
a class of size 50.

Join nonorthogonal pairs within each majority class. There are at most
$\lfloor(251-150)/9\rfloor=11$ edges on each side. Each side has an edge
since 50 orthogonal rows would complete to a Butson matrix by §4. Let
$u\ge u'$ count nonisolated vertices on the row and column sides, exchanging
$H$ with $H^*$ if necessary. Both sides have isolates.

Dephase the exceptional row $h$ and column $h'$ to ones. For a majority
row $i$ and an isolated majority column $j$, the equation $GH=HK$ reads

$$
\sum_{k\sim i}G_{ik}H_{kj}+G_{ih}=K_{h'j}.
$$

An isolated $i$ shows the right hand side is constant in $j$. A row of
minimum positive degree $d$ therefore gives a nonzero relation on at most
$d+1$ rows (including $h$) of the $50-u'$ isolated columns. The projection
test gives $51\le(d+1)(u'+1)$. But $1\le d<u$, $du\le22$ imply
$(d+1)(u+1)\le46$.

## Pure colours without isolates

Now both sides are pure. Write $G=nI+3T$ and $K=nI+3S$ with zero-diagonal
Hermitian Eisenstein matrices satisfying $TH=HS$. Each has total weight
$q=Q/9\le27$ above the diagonal, with edge weight the squared modulus.
First suppose neither support has an isolate.

A component of size $k$ and weight $w$ costs $2w-k\ge k-2$ in excess
over a matching. Total excess is at most $54-51=3$ on each side. Exactly
the isolated unit-weight edges have zero cost. All remaining components
together have at most nine vertices since $k\le3(2w-k)$ for each of them.
There is at least one such component on each side by odd order.

Each positive-cost row component has an eigenvalue $\lambda$ outside
$\{1,-1\}$, since the trace of its square is $2w>k$. Take a unit
eigenvector $v$ supported there. Then $v^*H$ is a left eigenvector of $S$
for $\lambda$, so is zero on every unit pair. If $l$ is the total number
of vertices outside unit pairs on the column side, Cauchy–Schwarz gives

$$
51-3\sqrt{2w}\le 51+3\lambda=\|v^*H\|^2\le kl.
$$

Here $k\le5$, $w\le4$ and $l\le9$, so $k\ge5$. The same applies to
columns. A size-five component spends all three units of excess, hence
$k=l=5$, contradicting the same inequality.

## Pure colours with isolates

An isolate on one side forbids every leaf on the other by $TH=HS$ and
the absence of zero entries in $H$. That other side now has at most 27
active (nonisolated) vertices, so both sides have isolates and neither has
leaves. Orient as before with $u\ge u'$ active vertices. Use the $51-u'$
isolated columns as $Y$. Since $TY=0$, the image of $T$ lies in the image
of $P$. For minimum active degree $d$ and rank $a$ of $T$ this implies

$$
51\le du'\le du\le54,\qquad 2\le a\le\lfloor uu'/51\rfloor .
$$

Indeed a column of degree $d$ has support of size $d$. All columns together
are supported on the $u$ active vertices. The rank is at least two by a
nonzero principal edge.

For $d=2$, $u\le27$ and the two neighbouring rows of $H$ agree up to a
fixed cube-root phase on all $51-u'$ isolated columns. After aligning,
the real part of their inner product is at least $51-3u/2\ge10.5$.
Yet the support has at least $du/2\ge26$ edges, so every edge weighs at
most two and the inner product has modulus at most $3\sqrt2$.

For the remaining possibilities $(2d-1)u<102$. Two distinct degree-$d$
neighbourhoods cannot intersect. Otherwise the corresponding columns of
$T$ are independent on at most $2d-1$ coordinates, contradicting the
projection test. Let $b$ count distinct such neighbourhoods and put
$h=54-du$. At least $u-h$ vertices have degree $d$. Counting their
incidences in the union of the $b$ disjoint neighbourhoods gives

$$
d(u-h)\le d^2 b+h,\qquad b\le a\le\lfloor u^2/51\rfloor.
$$

The first upper estimate uses that the total degree above the minimum is
at most $h$. The second uses disjoint supports. If $b=a$, one column per
neighbourhood spans the entire column space, so $db=u$.

| $d$ | $u$ | $h$ | lower bound on $b$ | upper bound on $a$ |
|---:|---:|---:|---:|---:|
| 3 | 17 | 3 | 5 | 5 |
| 3 | 18 | 0 | 6 | 6 |
| 4 | 13 | 2 | 3 | 3 |
| 6 | 9 | 0 | 2 | 1 |

Only $(3,18)$ survives. Every active vertex has degree three and every
edge has weight one. All neighbours of any vertex have identical
neighbourhoods since they share that vertex. This gives three copies of
$K_{3,3}$. Each has rank at least two, hence exactly two since $a=6$.
Bipartiteness and trace of the square equal to 18 give nonzero eigenvalues
$3,-3$ per copy. This leaves $51-6=45$ zero eigenvalues of $T$.
Thus $\det G=51^{45}(51^2-81)^3$ has valuation 45 at 17,
impossible for the norm of $\det H$.

## Numerical certificate and scope

Run `python research/mu3-ew/order51.py` from the repository root with
Python 3. It checks the integer ranges, valuation and final rational
estimate. The structural arguments above are mathematical proofs for
review, outside the Lean and main verification suites. Since the energy
envelope of §3.1 decreases in $t=\sqrt{2Q/(51\cdot50)}$, substituting
the smaller rational $0.44457514$ gives the stated strict upper bound.
The [existing construction](../../outputs/bw25_16.json) has $Q=375$.
The next pure shell to test is $Q=252$, where the three-unit excess
budget would grow to five.
