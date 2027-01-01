# When the arithmetic test alone constructs the distance

**Theorem.** Fix $0<\alpha<7/29$. For positive integers $m,j$ with
$1\le j\le m$ and $j\equiv m\bmod2$, put
$$
 d=m/j,\qquad \lambda=(d^2+3)/4,\qquad R=m/\lambda .
$$
Suppose $m$ is sufficiently large in terms of $\alpha$ and
$$
 1+m^{-\alpha}\le R<4/3.
$$
Then two ternary Hadamard matrices of some common order $n$ differ
on exactly $m$ rank-one rectangles of equal area $n/\lambda$.
The rectangles are disjoint in rows and columns. The second matrix
multiplies each by $\omega$. In particular the normalized distance
is **exactly** $R$.

The [inverse theorem](second-distance.md) gives the necessity of
the integer conditions on the whole short interval. Thus for any
fixed $\epsilon>0$, among the rationals in $[1+\epsilon,4/3)$
passing the [integer test](spectrum.md), at most finitely many can
fail to occur. Each small pair $(m,j)$ gives just one value of $R$.
The theorem leaves open small parameters and a shrinking interval
near one. There is no claim that the order $n$ is small.

**Counting distinct ratios.** Let $\mathcal R_M$ consist of the
distinct numbers in $(1,4/3)$ passing the integer test with $m\le M$.
The fraction of these numbers that do not occur is
$O_\alpha(M^{-\alpha})$ for every $0<\alpha<7/29$.

To see this, take $\alpha<\alpha'<7/29$. Throughout the interval
we have $j^2=m^2/(4m/R-3)\asymp m$. For a given $m$, the integers
$j$ with $1<R<1+m^{-\alpha'}$ lie in an interval of length
$O(m^{1/2-\alpha'})$ by this formula. Thus at most
$O(M^{3/2-\alpha'})$ pairs escape the theorem. On the other hand
there are $\gg M^{3/2}$ pairs even with $M/2<m\le M$ and
$11/10\le R\le6/5$. The interval for $j$ then has length
$\gg\sqrt M$ and either parity is available.
For $R=a/b$ in lowest terms we have $a\le4mj^2=O(M^2)$, and the
[divisor test](spectrum.md) gives $4bm-3a\mid9a^3$. Each divisor
determines at most one pair. The number of divisors is $O_\xi(M^\xi)$
for any $\xi>0$. Indeed for prime powers $p^e$ use
$e+1\le p^{e\xi/6}$ outside finitely many primes, with a constant
factor for each remaining prime. Taking $\xi=\alpha'-\alpha$
proves the assertion even after removing repetitions.

## 1. What the inverse problem asks us to construct

Write $K=\mathbb Q(\omega)$, $\mathcal T=\operatorname{conv}(\mu_3)$.
It suffices to construct a Hermitian involution $L$ of size $m$ with
diagonal $-1/d$ and a positive rational diagonal matrix $P$ such that
$$
 M=P^{-1/2} L P^{1/2}\ \text{has entries in }K,\qquad
 \tfrac d2 M_{xy}\in\mathcal T\quad(x\ne y). \tag{1}
$$
Indeed put
$$
 F=I+\bar\omega(I+dM)/2,\qquad F'=F+(\omega-1)I .
$$
These matrices have entries in $\mathcal T\cap K$ and diagonals
one and $\omega$. Conjugating by $P^{1/2}$ replaces $M$ by $L$.
Since $((I+dL)/2)^2-(I+dL)/2=(\lambda-1)I$, we get
$$
 FP^{-1}F^*=F'P^{-1}F'^*=\lambda P^{-1}.
$$
This is precisely the sufficient condition in Section 3 of the
[distance theorem](spectrum.md).
After clearing sizes and [lifting](rectangular-lift.md), the changes
are on the claimed rectangles.

The construction splits $m$ coordinates into groups. On the constant
directions we set the diagonal of the involution. On the remaining
directions we exchange an orthonormal basis along edges of a simple
graph, one exchange per edge. We choose two coprime odd squares
as group sizes. They represent $m$ exactly and make constant
unit vectors rational. The [unitary estimate from a bipartite
graph](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/5a6c02fc0934c661b0c1714f71d60d47dc57cc71/research/asymptotic-borders/edges.md) supplies the other basis vectors
at every large size. Only the entrywise inequalities use
approximation.

## 2. Two group sizes suffice

Set $\delta=R-1$, so $m^{-\alpha}\le\delta<1/3$ and
$d\asymp \sqrt m$. Choose squares $p<q$ of consecutive
odd positive integers, both squares in the interval
$$
 \left(\frac d2(1+\delta/12),\ \frac d2(1+\delta/8)\right). \tag{2}
$$
Indeed its length is $d\delta/48\gg d^{1-2\alpha}$, larger
in order than the $O(\sqrt d)$ gaps of odd squares, since
$\alpha<1/4$. The two square roots differ by two and are odd,
so $p,q$ are coprime.

Since
$$
 \frac{q^2}{m}<\frac{(1+\delta/8)^2}{1+\delta}\le1-\delta/2 ,
$$
there is an integer $s$ in $[m/q,m/p]$ with $sp\equiv m\bmod(q-p)$.
Indeed the interval has length $m(q-p)/(pq)>q-p$ and $p$ is
invertible modulo $q-p$. Take $(m-sp)/(q-p)$ groups of size $q$
and all other groups of size $p$. This gives
$$
 m=p_1+\cdots+p_s,\qquad s\equiv m\equiv j\bmod2 .
$$
We record the estimates
$$
 s\asymp d,\quad \tfrac34 s < p\le q\le(1-\delta/2)s,\quad
 q-p\le\delta s/24. \tag{3}
$$
The upper bound uses $q/s\le q^2/m$. The lower uses $p/s\ge p^2/m$
and $(1+\delta/12)^2/(1+\delta)>3/4$ with a uniform positive
margin for $0\le\delta\le1/3$. The last estimate follows from
(2) and $s\ge q>d/2$.

## 3. A scaled rational involution on the constants

We use the following elementary diagonal prescription. If
$0\le b_i\le1$ are rational and have integral sum, there is a real
orthogonal projection $A$ with diagonal $b_i$, and positive rationals
$w_i$ such that $A_{ik}/\sqrt{w_iw_k}$ is rational for all $i,k$.
The weights can be taken arbitrarily close to one.

To prove this, start with the integral case and use induction on
the number of nonintegral entries. Replace two such entries $a,b$
by $c=a+b-e$ and $e$, where $e=0$ for $a+b\le1$ and $e=1$
otherwise. In the projection given by induction the coordinate of
$e$ has no off-diagonal entries, by idempotence. Rotate these two
coordinates with cosine and sine $\sqrt z,\sqrt{1-z}$, where
$z=(a-e)/(c-e)\in(0,1)$. This restores $a,b$. If $w$ was the
weight of the first coordinate, take $wz,w(1-z)$ as the new weights.
The entries against the other coordinates acquire the corresponding
square roots up to signs. The entry within the pair is
$\pm(c-e)\sqrt{z(1-z)}$, so the assertion follows. Finally multiply
each weight by an independent rational square.

Apply the prescription to $b_i=(1-p_i/d)/2$, whose sum is $(s-j)/2$.
Here $1/5\le b_i\le1/4$. Then $W=2A-I_s$ is a real symmetric
involution with diagonal $-p_i/d$. We have
$$
 \sqrt{w_k/w_i}\,W_{ik}\in\mathbb Q,\qquad
 |W_{ik}|\le2\sqrt{b_i b_k}\le\tfrac12\quad(i\ne k). \tag{4}
$$
The inequality uses positivity of $A$. Take $|w_i-1|\le1/d$.

We need just one refinement. Combine consecutive terms, carrying
forward the nonintegral part of their sum and starting a new block
when the sum is integral. If $a$ is the incoming remainder and
$b$ the next entry, the coefficient $\sqrt z$ on the old remainder
in the reverse rotation is at most $\sqrt{4/5}$. Indeed
$z=a/(a+b)\le1-b$ when $a+b\le1$, and
$z=(1-a)/(2-a-b)\le b$ otherwise. Thus
$$
 |W_{ik}|\le 2(4/5)^{(|i-k|-1)/2}\quad(i\ne k). \tag{5}
$$
For $i<k$ in a common block, the coordinate $k$ is split off
before $i$ when undoing the rotations. Its entry against the
remainder has modulus at most one in the projection. Every split
at $k-1,\ldots,i+1$ multiplies that entry by the old-remainder
coefficient since the integral coordinate has zero cross entries.
At $i$ the last coefficient is at most one. Different blocks have
zero cross entries. This proves (5).

## 4. A basis whose entries approximate zero or a third root

Fix $2\alpha<\rho<14/29$. Let $a$ be either group size, with
weight $w$. We need an orthonormal basis with first vector
$v=\mathbf1/\sqrt a$ and, for every other vector $g$,
$$
 \sqrt w\,g\in K^a,\qquad
 \operatorname{dist}(\sqrt a\,g_x,\{0\}\cup\mu_3)=O(a^{-\rho})
 \quad\text{for all }x. \tag{6}
$$
By [the unitary estimate, (2) and Section 3](https://github.com/dongxuelian2/order15-mu3-maxdet/blob/5a6c02fc0934c661b0c1714f71d60d47dc57cc71/research/asymptotic-borders/edges.md)
there is such a basis without the algebraic condition, at every
sufficiently large order. In that construction the coordinates
are edges. Local conference matrices on the two partitions of
the edges control the entries of their product. A feedback
step adjusts the order and a rotation fixes the first column.
The proof below obtains the field condition exactly.

**Exact rationality after rescaling.** Since $a$ is a square,
$v$ has rational entries. A unitary over $K$ takes
the first coordinate vector $e$ to $v$. For instance, with
$h=e-v$ use $I-hh^*/(h^*e)$, which is unitary since
$2\operatorname{Re}(h^*e)=h^*h$. Its other columns give a basis
of $v^\perp$. Since $a\equiv1\bmod4$ we can group them in fours.
By Lagrange's four-square theorem, $w$ is a sum of four rational
squares, on clearing a square denominator. For $w=r^2+s^2+x^2+y^2$
the rational matrix
$$
 D=\begin{pmatrix}
 r&-s&-x&-y\\s&r&-y&x\\x&y&r&-s\\y&-x&s&r
 \end{pmatrix}
$$
satisfies $D^T D=wI_4$. Change each group of four by $D/\sqrt w$.
This gives an orthonormal basis rational over $K$ after the
scaling in (6).

Unitary changes of basis with entries in $K$ are dense among all
unitaries. To see this, first perturb away the eigenvalue $-1$
by multiplication by a phase close to one. Such unitaries are Cayley
transforms $(I-B)(I+B)^{-1}$ of skew-Hermitian matrices. Approximate
the latter by skew-Hermitian matrices over $K$, using density in the
plane and density of the rational multiples of $\omega-\bar\omega$
on the imaginary axis. The transforms preserve the field and
converge. Hence we can approximate the other columns built
above to entrywise error at most $1/a$ while keeping the exact
first column and the required rationality. This proves (6).

## 5. Where to exchange the remaining basis vectors

Put $\beta=\delta/100$. Forbid all pairs $ik$ with $i\ne k$
and $|W_{ik}|>\beta$. By (5) the maximum forbidden degree $f$
is $O(1+\log(1/\delta))=O(\log s)$.

There is a simple graph on the groups with degrees $p_i-1$ using
no forbidden pair. We prove this in the complement. Include all
forbidden edges there, of degrees $f_i$. The remaining degrees
are $r_i=s-p_i-f_i$, of even sum since $s\equiv m\bmod2$.
For $r=\max r_i$ we have
$$
 \delta s/2-f\le r\le s/4,\qquad \min r_i\ge 4r/5 .
$$
Indeed $r-\min r_i\le q-p+f\le\delta s/24+f$ by (3), and
$f=o(\delta s)$ since $\delta\ge m^{-\alpha}$ and $\alpha<1/2$.

On allowed pairs take a graph $G$ of maximum edge count with
degrees at most $r_i$. If any deficits remain, the deficient
vertices are pairwise adjacent or forbidden, thus number at most
$r+f+1$. Pick two deficits at vertices $i,j$, allowing $i=j$
for two units at the same vertex. There are at least
$(s-r-f-1)4r/5$ oriented edges in $G$ by counting saturated
vertices. Of these, at most $2(r+f+1)r$ fail the test that their
first vertex $x$ is available to $i$ and their second vertex $y$
to $j$. Here available excludes equality, adjacency and forbidden
pairs. Since $r\le s/4$ and $f=o(s)$, the first bound exceeds
the second. Delete such an available edge $xy$ and insert $ix,jy$.
The new edges are distinct and neither is a loop. Indeed $i=y$
would make $ix$ an existing edge, and similarly $j=x$ is impossible.
The degree bounds hold. This contradicts maximality. Taking the
complement of the union of $G$ and the forbidden edges proves the
claim.

## 6. The exact involution and the triangle constraint

In each group choose the basis of Section 4 with weight $w_i$.
On the span of the normalized constant vectors $v_i$ let $L$ act by
$W$ in that basis. Assign the other $p_i-1$ vectors bijectively to
the neighbours of $i$ in the graph of Section 5. For each edge
exchange the two vectors assigned to one another. This defines a
Hermitian involution. In point coordinates every entry of the
block within group $i$ equals $W_{ii}/p_i=-1/d$ since no exchange
stays in a group.

Take $P$ to have weight $w_i$ throughout group $i$. For distinct
groups $i,k$ and points $x,y$ in them, we get
$$
 M_{xy}=\sqrt{w_k/w_i}\left(
       W_{ik} v_i(x)\overline{v_k(y)}+g_{ik}(x)\overline{g_{ki}(y)}
                            \right), \tag{7}
$$
where the second term is absent on nonedges and $g_{ik}$ denotes
the assigned vector. This lies in $K$. For the first term use
(4) and $v_i,v_k$ over $K$. For the second, after incorporating
the initial factor, use
$(\sqrt{w_i}g_{ik}(x))\overline{(\sqrt{w_k}g_{ki}(y))}/w_i$.

Within a group the required off-diagonal entry of $dM/2$ is $-1/2$,
which belongs to $\mathcal T$. In (7) the factor after extracting
the group sizes is
$$
 a_{ik}=\frac{d\sqrt{w_k/w_i}}{2\sqrt{p_i p_k}}
       \le\frac{1+O(1/d)}{1+\delta/12}.
$$
On nonedges (4) gives $|a_{ik} W_{ik}|\le1/2$, inside the inscribed
disk of $\mathcal T$ regardless of the constant phases. On edges,
by (6), the entry of $dM/2$ is $a_{ik}(\zeta+e)$ for some
$\zeta\in\{0\}\cup\mu_3$ and $|e|\le\beta+O(d^{-\rho})$. Since
$\rho>2\alpha$, we have $d^{-\rho}=o(\delta)$. Consequently
$a_{ik}(1+2|e|)<1$ uniformly. Convexity and the same inscribed
disk put the entry in $\mathcal T$. This proves (1) and completes
the construction.
