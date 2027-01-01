# Exact normalized distances and the four-thirds threshold

Write $\mathcal T=\operatorname{conv}(\mu_3)$, $K=\mathbb Q(\omega)$
where $\omega=e^{2\pi i/3}$, and let $\mathcal D$ be the set of
positive entrywise Hamming distances between ternary Hadamard
matrices divided by their order, allowing all orders.

**Theorem.**

* The ratios $t/n$ for pairs using **both** change multipliers
  $\omega$ and $\bar\omega$ are exactly $\mathbb Q\cap[4/3,\infty)$.
  In particular every rational number at least $4/3$ belongs to
  $\mathcal D$.
* In $(1,4/3)$ both $\mathcal D$ and the omitted rational numbers
  are dense. For any fixed rational in this interval, membership
  is equivalent to the existence of rational block data of one
  of finitely many explicit sizes, given in Section 3. For any
  $0<\alpha<1/2$ the [arithmetic criterion](large-spectrum.md)
  alone suffices for all sufficiently large candidate sizes $m$
  with $R\ge1+m^{-\alpha}$. There is
  an [infinite family of arithmetic exceptions](natural-gap.md)
  approaching one that rules out sufficiency on the full interval.
  There is also a [sufficient test over the reals](projection-squares.md),
  using the density of projections with a specified diagonal.
* Arbitrary finite families of these configurations can be combined
  at a single order, with distances adding across the families.

The lower bound $4/3$ with both multipliers follows from
[Section 1 of the inverse theorem](second-distance.md).
The conclusions on numerical distances and their sums hold also
after minimizing over equivalences, by
[preservation under enlargement](equivalence-distance.md).
The multipliers themselves refer to a fixed choice of representatives.
The lower bound one is attained by a row scaling in the fixed-label
metric. Rationality of all distances is immediate.
The construction is an existence proof and can require very large
orders.

## 1. Four rectangles realize an interval of rational numbers

We first obtain every rational $R$ with $4/3\le R<8/3$. Choose
positive integers $a\ge b$ such that
$$
 u=b/a,\qquad R=\frac8{3(1+u)} .
$$
Take four row groups of sizes $(b,a,2b,2a)$ and four column groups
of sizes $(2a,2b,a,b)$. The diagonal rectangles have common area
$2ab$. Prescribe constant entries on these blocks by
$$
 F=\begin{pmatrix}
 1&\bar\omega&\omega&\omega\\
 u\bar\omega&1&u\omega&\omega\\
 -\bar\omega/2&-\bar\omega/2&1&\omega\\
 -u\bar\omega/2&-\bar\omega/2&u\omega&1
 \end{pmatrix}.
$$
Let $F'$ change the diagonal into
$(\omega,\omega,\bar\omega,\bar\omega)$, leaving everything else
unchanged. All entries belong to $\mathcal T\cap K$, since
$0\le u\le1$ and $-\bar\omega/2=(1+\omega)/2$.

Write $W=\operatorname{diag}(1,u,1/2,u/2)$. Then
$$
 FWF^*=F'WF'^*=\tfrac32(1+u)W. \tag{1}
$$
Indeed the inner products of rows 1 and 2 and of rows 3 and 4
are $u(1+\omega+\bar\omega)$ and half that quantity. In each
cross product the first two terms cancel the last two. These
identities and the norms hold for both matrices.

Let $A,A'$ be the expanded arrays. In orthonormal bases of group
indicators they have matrices $\sqrt{2ab}\,W^{-1/2}FW^{1/2}$
and its primed version. They vanish on the perpendicular spaces.
Thus both row Grams equal $3b(a+b)$ times the same projection,
and both column Grams equal $3b(a+b)$ times the projection onto
the column indicators. The change vanishes on the kernel of this
last projection. By the [rectangular norm test](rectangular-lift.md)
at scale $\lambda=3b(a+b)$ the two patterns lift together. They
change $8ab$ entries before enlargement, giving exactly
$8ab/\lambda=R$.

## 2. Adding distances independently

Given finitely many configurations, each a finite family of
ternary Hadamard matrices at a common order within the family,
take the product $N$ of their orders. For each family tensor its
members with a fixed representative from every other family.
All matrices now have order $N$, with normalized distances within
each family unchanged.

Select one member of each enlarged family. Their direct sum $B$
has entries in $\{0\}\cup\mu_3$ and $BB^*=NI$. The
[square lifting theorem](lifting-lemma.md) realizes it in order
$Nh^2$. Every choice of the summands is then available on the
same array of blocks. In fact all summands are third-root matrices,
so replacing any of them just changes the corresponding constant
blocks. Normalized distances add across summands.

In particular $\mathcal D$ is closed under addition. For rational
$R\ge4/3$ put $k=\lfloor3R/4\rfloor$. Then $4/3\le R/k<8/3$,
so $k$ copies of Section 1 give $R$.

## 3. A condition of bounded dimension for short distances

Let $1<R=a/b<4/3$ in lowest terms. The following test is necessary
and sufficient. It reduces possible matrix sizes to a finite list.
It does not assert an algorithm for finding rational points.

Choose integers $m,j$ satisfying
$$
 1\le j\le m,\qquad j\equiv m\pmod2,\qquad
 (4bm-3a)j^2=am^2. \tag{2}
$$
Only finitely many $m$ are possible, since $s=4bm-3a$ is a positive
divisor of $9a^3$. Indeed $s$ divides $am^2$ and hence
$a(4bm)^2\equiv9a^3\bmod s$.

The remaining data are positive rational heights $r_i$ and
an $m\times m$ matrix $F$ with entries in $\mathcal T\cap K$
and diagonal one. Put $P=\operatorname{diag}(r_i)$ and
$F'=F+(\omega-1)I$. Require
$$
 FP^{-1}F^*=F'P^{-1}F'^*=(m/R)P^{-1}. \tag{3}
$$

**Necessity.** The [short-distance theorem](second-distance.md)
gives (2) and $m$ rectangles of a common area $c$. Take $r_i$ to
be their heights, so the widths are $c/r_i$. By conjugation and
phase scalings we may assume that the changes are from one to
$\omega$. Let $F$ record the averages of all blocks between the
designated row and column groups. The compressed matrix in
Section 3 of that proof is $P^{1/2}FP^{-1/2}$. Both compressed
Grams equal $(n/c)I=(m/R)I$, giving (3).

**Sufficiency.** Scale all the $r_i$ together to integers, choose
a common multiple $c$ and expand the two matrices to constant
blocks of sizes $r_i$ by $c/r_j$. On the normalized indicator
spaces these arrays are $\sqrt c$ times the compressed matrices
above, and vanish on the perpendicular spaces. Just as in
Section 1 they satisfy both conditions of the rectangular norm
test with $\lambda=cm/R$. Exactly $cm$ positions change, proving
the claimed ratio.

## 4. Dense values and dense rational omissions

The [quartet construction](exact-lift.md) gives density of the
attained ratios. To see the obstruction, (2) implies that $as$
is a square since $as=(am/j)^2$. For example $R=6/5$ would
require $s=20m-18$ to divide $1944=2^3 3^5$ with $6s$ a square.
The choices
$$
 s\in\{6,24,54,216,486,1944\}
$$
are all impossible modulo twenty.

In any open subinterval of $(1,4/3)$ take a large prime numerator
$a>3$. There are at least a constant times $a$ choices of
denominator $b$ placing $a/b$ in that interval, all coprime to $a$.
But $s\mid9a^3$ and $as$ square force
$$
 s\in\{a,9a,a^3,9a^3\}.
$$
In each case $b$ divides $(s/a+3)/4$, since $4bm=s+3a$ and
$\gcd(a,b)=1$. These four integers have size $O(a^2)$ and together
have only $O(a^{2/3})$ divisors. Indeed the divisor count of
an integer $n$ is $O(n^{1/3})$ by multiplying
$e+1\le p^{e/3}$ for prime powers $p^e$ with $p\ge8$, and
allowing a bounded factor for each smaller prime. Hence some
rationals in every such subinterval are omitted.
