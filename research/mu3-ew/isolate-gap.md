# A strict gap for pure colours with isolates

**Theorem.** There exist absolute constants $\delta>0$ and $n_0$
with the following property. Let $n\equiv15\bmod18$, $n\ge n_0$.
Suppose the ternary matrix $H$ has one row colour and one column
colour. If either Gram support has an isolate, then
$$
Q(H)\ge (6+\delta)n.
$$
The argument does not specify $\delta$.

We use the [principal-minor identity](kernel.md) and compare the
edges incident to a vertex on each side. Even a very small exceptional component
must satisfy the same local comparisons as a typical component.
In the last step the entrywise estimates yield an **exact** cubic
equation on a quotient matrix.

## 1. Uniform comparisons

Suppose the theorem fails. By the [linear bound](pure-degree.md)
there is a sequence with $n\to\infty$ and
$$
HH^*=nI+3T,\qquad H^*H=nI+3S,\qquad
D=\|T\|_F^2=\|S\|_F^2=2Q/9=(4/3+o(1))n.
$$
We pass to subsequences without changing notation. The two supports
both have isolates, since one isolate precludes leaves on the other
side by $TH=HS$ and $D<2n$. Write $u,v$ for their numbers of active
vertices and put $x=n/v$. The projection and moment estimates of
§1 of the linear bound give
$$
u\asymp v,\qquad x=O(\sqrt n),\qquad
d_i,d'_j\asymp x \quad\text{on the active supports}.
$$
Indeed each active degree is at least $n$ divided by the opposite
support size. Thus $n\max(u/v,v/u)\le D$ and $uv\ge2n$.
Temporarily orient the smaller support first. For $d_i\ge n/u$
the moment bound gives
$$ (n-3\sqrt D-D+nv/u)d_i\le nD/u. $$
Its left coefficient exceeds $n/2$. The other degrees satisfy
$(n-3\sqrt D)d'_j\le D\max_i d_i$. This proves the uniform claims.
Hence $HSH^*=nT+3T^2=nT+o(n)$ entrywise. Each entry on the left
has modulus at most $D=(4/3+o(1))n$, so
all edges are units by discreteness, also on the other side.

For an edge $ik$ of $T$ and an edge $jl$ of $S$ write
$$
T_{ik}=\sigma_{ik}\theta_{ik},\qquad
S_{jl}=\sigma'_{jl}\psi_{jl},
$$
where signs lie in $\{\pm1\}$ and phases in $\mu_3$.
Call a comparison successful if
$$
\theta_{ik}H_{kj}=\overline{\psi_{jl}}H_{il}
\quad\Longleftrightarrow\quad \sigma_{ik}=\sigma'_{jl}. \tag{1}
$$
For a fixed $ik$, let $P,M$ be the counts of oriented edges of
$S$ with the same and with the opposite sign. Taking real parts of
$(HSH^*)_{ki}$ after multiplying by $T_{ik}$ gives
$$
 n+o(n)=P+M/2-3e_{ik}/2 ,
$$
where $e_{ik}$ counts unsuccessful comparisons. Indeed the best
terms have real part one or one half, respectively. Every error
costs $3/2$. This holds uniformly and also after adjunction, which
gives the same test with the roles exchanged.

Two different rows of $T$ force the corresponding rows of $H$ to
disagree at the starting points of at least $(2/3-o(1))n$ oriented
edges of $S$. This holds after any rephasing by third roots.
Indeed subtract the two equations in a column where the entries
differ by $z\ne0$ and divide by $z$. When $|z|=1$ each real part
is at most $3/2$, being a difference within one signed set of roots.
For $|z|\ge\sqrt3$ each term has modulus at most one.

Both sides must have the same signs present, since $P=0$ is
impossible. If only one sign were present, each edge would have
$(2/9+o(1))n$ errors. Two neighbours of a vertex, rephased to make
their incident edges equal, would disagree at the starting points
of at most $(4/9+o(1))n$ oriented edges. Hence their rows of $T$
would be proportional. As in the linear bound, both supports would
be bipartite, contrary to the [kernel theorem](kernel.md).
Thus both signs occur. Since $P\ge2n-D-o(n)$ for either sign,
each has $(2/3+o(1))n$ oriented edges on either side. In particular
$e_{ik}=o(n)$ uniformly, including at exceptional vertices.

Call two active vertices of $T$ equivalent if their rows differ by a
third-root factor. All references to **classes** below use this
equivalence on either side. After row phases we can make the rows
within each class identical. The classes have no internal edges,
and between classes the entries are constant. The quotient has one
vertex per class and the corresponding unit entries.

If $k,k'$ are neighbours of $i$ by edges of the same sign but belong
to different classes, the values
$\theta_{ik}H_{kj},\theta_{ik'}H_{k'j}$ agree on all but $o(n)$
oriented edges $jl$ of that sign by (1). They disagree on all but
$o(n)$ oriented edges of the **opposite** sign by the preceding
lower bound on disagreement. In particular there can be at most two
neighbour classes of a given sign. A third would give three distinct
values all avoiding $\overline{\psi_{jl}}H_{il}$ on almost every
edge of the opposite sign. Also, writing $p'_j,m'_j$
for the positive and negative degrees in $S$, such a pair implies
$$\sum_j\min(p'_j,m'_j)=o(n). \tag{2}$$
For each $j$ the two values agree or disagree independently of $l$,
so at least the minority count is charged to one of the two errors.

If on one side no vertex sees two classes of the same sign, that
support is bipartite. To see this, temporarily combine even the
classes with opposite row ratio. If both orientations occur in a
combined class, every adjacent class sees both signs there and can
have no other neighbour. Such a class cannot lie on a cycle of
the combined quotient. Every remaining cycle must alternate signs,
so is even. The kernel obstruction says that the two sides cannot
both be bipartite. Orient the matrix once and for all so that $T$ is
not bipartite. Thus (2) holds for $S$.

## 2. The two degree scales

By (2) we can partition the active vertices of $S$, apart from
$o(v)$ exceptions, into $J_+,J_-$ on which the minority degree is
uniformly $o(x)$ and the majority sign is the indicated one. For
instance, if $\alpha_n=n^{-1}\sum_j\min(p'_j,m'_j)>0$, discard the
vertices with minority degree above $x\sqrt{\alpha_n}$. There
are at most $v\sqrt{\alpha_n}$ of them.
Each set has size comparable to $v$ since each sign contributes
$(2/3+o(1))n$ to the degree sum.

Write $p_i,m_i$ for the positive and negative degrees at $i$ of $T$.
There are constants $A,B>0$ such that, after passing to a
subsequence,
$$
\begin{array}{lll}
d'_j=(A+o(1))x &\text{on }J_+\text{ apart from }o(v)\text{ vertices},&
p_i+m_i/2=(A+o(1))x\quad(p_i>0),\\
d'_j=(B+o(1))x &\text{on }J_-\text{ apart from }o(v)\text{ vertices},&
m_i+p_i/2=(B+o(1))x\quad(m_i>0).
\end{array} \tag{3}
$$
On the right the estimates hold for **every** such vertex, even if
it has only one incident edge of the indicated sign.

Here is the argument for $J_+$. Consider the two lists of roots
at $i,j$,
$$
a_k=\theta_{ik}H_{kj},\qquad b_l=\overline{\psi_{jl}}H_{il},
\qquad \sum_k\sigma_{ik}a_k=\sum_l\sigma'_{jl}b_l. \tag{4}
$$
The last identity is $TH=HS$. Fix $i$ and one positive neighbour
$k_0$. For all but $o(v)$ vertices $j\in J_+$, all but $o(x)$
of the $b_l$ equal $\alpha=a_{k_0}$ by (1). Also for these $j$,
apart from another $o(v)$ exceptions, at most $o(x^2)$ pairs
$k,l$ violate (1), by summing its error count over $k$ and using
$n=vx$. Consequently all but $o(x)$ positive $a_k$ equal $\alpha$
and all but $o(x)$ negative $a_k$ differ from it. Take real parts
after dividing (4) by $\alpha$. This gives
$d'_j=p_i+m_i/2+o(x)$. The exceptional sets may depend on $i$, but
their sizes and all errors are uniform. Compare each $i$ with one
fixed choice by intersecting the two good sets in $J_+$. This proves
(3) by compactness, including the assertion for $J_-$ by reversing
both signs in (4).

We need a refinement when $i$ has two positive neighbour classes.
Then both classes have size $p_i/2+o(x)$ and
$$m_i+p_i/2=(B+o(1))x \tag{5}$$
even if $m_i=0$. Indeed pick one representative of each class and
work on $J_-$. Their $a$ values are distinct for all but $o(v)$
of these $j$, by Section 1. By (1) almost all $b_l$ must equal the
third root $\beta$ missing from the two values. All but $o(x)$
negative $a_k$ equal $\beta$. Furthermore, all but $o(x)$ positive
$a_k$ coincide with their respective representative values. For each
$k$, comparison with the opposite class representative forces it to
avoid that value and (1) forces it to avoid $\beta$. The errors sum
to $o(vx)$ over $k,j$, so these conclusions hold simultaneously
outside $o(v)$ choices of $j$ for the fixed $i$. Divide (4) by
$\beta$. The opposite imaginary parts of the two representative
values give equal class sizes up to $o(x)$, and the real part gives
(5). We also use the sign-reversed statement.

Because $T$ is not bipartite, some vertex sees two classes of a
single sign. Combining (3) and (5) there gives $A\le2B$ and $B\le2A$.
At **every** mixed vertex of $T$,
$$
p_i=(a+o(1))x,\quad m_i=(b+o(1))x,\qquad
a=(4A-2B)/3,\quad b=(4B-2A)/3. \tag{6}
$$

## 3. The boundary ratios

Suppose $A=2B$, allowing interchange of signs. Every vertex
with $p_i>0$ has $p_i=(A+o(1))x$
and $m_i=o(x)$. Call it a positive vertex for this section.
All other active vertices see only negative edges. By the reverse
of (5) such a negative vertex sees a single class, since two would
give $A=B/2$. Every positive class has size at least
$(A/2-o(1))x$, by considering it from any positive edge entering it
and using the equal-size conclusion of Section 2. Hence no negative
edge can join two positive vertices.

The positive subgraph on classes has maximum degree two. Its cycles
have length three or six. Indeed follow six consecutive edges along
a cycle, allowing repetitions, and normalize the phases along this
walk. One may phase each occurrence separately, since all comparisons
only use the two occurrences being compared. At distance two the
classes are distinct. On all but $o(n)$ positive oriented edges
$jl$ of $S$ consider the seven successive values
$H_{ij}\psi_{jl}$ at even positions and $H_{il}$ at odd positions,
using the current vertex as $i$ and numbering from zero. They
are constant by (1). For an even-to-odd step use the row edge
oriented from the odd vertex to the even one and the column edge
$jl$. For the odd-to-even step use the row edge from the even
vertex to the odd one and the reversed column edge $lj$, using
$\psi_{lj}=\overline{\psi_{jl}}$. On all
but $o(n)$ negative oriented edges the sequence has no equality at
distance one or two, hence repeats with period three. In either
case its endpoints coincide. By the
subtraction estimate the endpoints must be in the same class,
so the cycle length divides six.

Let $s_C$ be the size of a class modulo three. At each vertex,
the signed sum of neighbouring sizes vanishes modulo three, since
an isolated column is annihilated by $T$ and reduces to ones
modulo $1-\omega$. Each negative edge touches a class of size
zero modulo three, by the single class seen at the negative end.
More precisely, any positive vertex seeing a negative edge belongs
to a class of size zero modulo three. If a positive edge joins
two classes of nonzero sizes, both ends must therefore have a
second positive neighbour of nonzero size. Continuing around the
resulting cycle gives $s_{i+2}=-s_i$ throughout, impossible on
a cycle of length three or six with nonzero sizes.

Thus every edge has an end in a class of size divisible by three.
Writing $T=XRX^*$ with the class indicator
matrix $X$ and quotient matrix $R$ shows that $(RX^*X)^2=0$
modulo $1-\omega$. The resulting nilpotence of $T$ contradicts
$\det((n/3)I+T)\not\equiv-1\bmod3$. Indeed nilpotence would give
$(n/3)^n\equiv-1\bmod3$, whereas the determinant is the norm
of $\det H/(1-\omega)^n$. This quotient is an Eisenstein integer
since $3^n$ divides $|\det H|^2$ and $1-\omega$ is the only prime
above three up to associates. An Eisenstein norm is a square
modulo three. This excludes the boundary.

## 4. The interior ratios and the typical components of $S$

Now $a,b>0$. By (5) and its reverse every unmixed active vertex of
$T$ sees a single class. We claim that in $S$ the mixed vertices
number $o(v)$, every unmixed active vertex sees a single class,
and (3), (6) hold with $T,S$ interchanged and the same scale $x$.
There are two ways this can happen, according to the limiting
fraction of mixed vertices in $T$.

If it tends to zero, $T$ satisfies the analogue of (2), with both
signs represented by order $u$ unmixed vertices. By (3) the degrees
on these two sets are uniformly $(A+o(1))x,(B+o(1))x$. Thus the
argument of Section 2 applies in reverse. Keep the same $x=n/v$
throughout, since $ux\asymp vx=n$ suffices for the averaging and
the degrees on the two unmixed sets already fix $A,B$. Every mixed
vertex of $S$ has both sign degrees comparable to $x$, so the
count follows from (2).

Otherwise pass to a subsequence with at least a fixed positive
fraction of mixed vertices in $T$. Their minority counts sum to
order $n$ by (6). Applying Section 1 with the sides interchanged,
no vertex of $S$ sees two classes of the same sign.
In particular $S$ is bipartite. To obtain the degree estimates,
fix any active $j$ of $S$, with no assumption on its minority degree.
Choose one $l$ of each sign present at $j$. For a typical mixed $i$
of $T$, among the lists (4) all but $o(x^2)$ pairs satisfy (1)
and each chosen $l$ makes only $o(x)$ errors.
This follows by summing the uniform error
bounds with $S$ fixed and averaging over the mixed $i$.
If both signs occur at $j$, their representatives have distinct values
$\alpha,\beta$ since each sign occurs order $x$ times at $i$.
All but $o(x)$ entries of each sign in *both* lists must have the
corresponding value, by comparison with the representatives and
then with the two large groups at $i$. Since $\alpha,\beta$ are
linearly independent over the reals, (4) implies
$p'_j=p_i+o(x)$ and $m'_j=m_i+o(x)$. If only one sign occurs at
$j$, take real parts as in (3) to get its degree. This proves the
claim also in this case.

Consequently all but $o(v)$ active vertices of $S$ lie in detached
complete bipartite components of a single sign with rank-one
rectangular blocks. Their part sizes are both $(A+o(1))x$ for a
positive component, $(B+o(1))x$ for a negative one. Indeed, any
unmixed vertex touching a mixed one sends all its edges to mixed
vertices since it sees only one class. There are only $o(v)$ such
unmixed vertices by counting those edges. The remaining unmixed
vertices have only unmixed neighbours, themselves seeing just one
class, giving the asserted components.

## 5. The exceptional vertices also obey an exact constraint

For each mixed vertex $i$ of $T$, the row of $H$ on the active
columns of $S$ is within $o(\sqrt v)$ of the row space of $S$,
uniformly in $i$. To see this, choose one neighbour of each sign
at $i$. In a typical component from Section 4 make its rectangular
block constant by column phases. For each part $C$ facing a part
$F$, the comparisons (1) of the matching sign require $H_{il}$,
$l\in C$, to equal the same value for each fixed $j\in F$,
apart from the comparison errors. Choose $j$ minimizing the errors
into $C$. This gives a constant approximation on $C$ with at most
the number of such errors divided by $|F|$ exceptions. Summed over
all typical parts the count is $o(n)/\Omega(x)=o(v)$. The omitted
vertices number $o(v)$ as well. Each indicator of a typical part
lies in the rephased row space, proving the assertion.

In particular, two mixed vertices of $T$ in the same class have
equal rows of $H$ after the class rephasing on all but $o(v)$
active columns. Indeed the row difference annihilates $S$ by
$TH=HS$. Restricted to the active columns it is orthogonal to
the row space just used, so its squared norm is $o(v)$.

It follows that a mixed vertex cannot have as all its neighbours
of one sign a single class of mixed vertices. For instance, suppose
all its positive neighbours form one such class. Work on $J_-$
in (4). By the negative-neighbour comparison, almost all $b_l$
and almost all negative $a_k$ coincide with a root $\beta$, and
almost all positive $a_k$ differ from it. The preceding row
approximation, summed over the positive class, shows that almost
all the latter terms coincide with a single root, for all but $o(v)$
choices of $j$. Taking imaginary parts after division by $\beta$
contradicts $p_i\asymp x$.

Consider now a mixed vertex $i$ touching an unmixed vertex,
say by a positive edge. The class of $i$ has size $(A+o(1))x$,
since it is the sole class seen at the unmixed vertex. No mixed
vertex can see this class by a positive edge since $a<A$.
Nor can it see it by a negative edge. A lone negative class of
mixed vertices was just excluded, and with two classes each would
have size $(b/2+o(1))x$, where $b/2<A$ by the strict ratio
inequalities. Thus all neighbours of the class of $i$ are unmixed,
each seeing just that class. This gives a bipartite component.

All components with unmixed vertices are therefore bipartite.
As $T$ is not bipartite, there is a component consisting entirely
of mixed vertices. Every vertex there sees two classes of each
sign. Each class, viewed from a positive neighbour, has size
$(a/2+o(1))x$, and viewed from a negative neighbour it has size
$(b/2+o(1))x$. Therefore
$$
A=B,\qquad a=b=2A/3.
$$
In every all-mixed component the classes have size $(A/3+o(1))x$.

## 6. A cubic identity and the kernel obstruction

Put $L=Ax$. We have the uniform entrywise estimate
$$
T^3-L^2T=o(x^2).
$$
Indeed, on each typical component of $S$, the cube is the product
of the two part sizes times $S$, since its rectangular block has
rank one. The product is $L^2+o(x^2)$ uniformly. On the remaining
$o(v)$ active vertices the absolute row sums of $S$ are $O(x)$.
Thus the sum of absolute values of all entries of $S^3-L^2S$
is $o(nx^2)$. Now use
$$
H(S^3-L^2S)H^*=(nI+3T)(T^3-L^2T).
$$
Entries of $T^4$ are $O(x^3)$ by counting walks with fixed ends,
and entries of $T^2$ are $O(x)$. This proves the estimate since
$x=o(n)$.

Let $R$ be the quotient matrix of any all-mixed component of $T$.
Writing the cube of the original component in terms of classes
inserts two class sizes in each length-three walk in $R$. All
sizes are $L/3+o(x)$ and there are at most $4^3$ walks from any
given vertex. Hence every entry of $R^3-9R$ is $o(1)$, uniformly
over all such components. These entries are Eisenstein integers,
so in fact
$$R^3=9R.$$

The eigenvalues of $R$ lie in $\{0,3,-3\}$. Since its trace is
zero its rank is $2k$ and the product of its nonzero eigenvalues
is $(-9)^k$. All its nonsingular principal determinants of order
$2k$ are equivalent modulo norms from $\mathbb Q(\omega)$ by the
basis argument of the kernel note. Their sum is $(-9)^k$ by the
characteristic polynomial. For each prime congruent to two modulo
three at least one such determinant is thus prime to it, and hence
all have even valuation there.

Taking one representative per class identifies such a minor of
$R$ with a principal minor of full rank in the original component.
The bipartite components have even rank and the same even-valuation
property by the kernel note. This accounts for all of $T$.
For $S$, either it is bipartite as in the positive-fraction case
of Section 4, or the mixed fractions on both sides tend to zero
and Sections 4–6 apply in reverse. In that case all the estimates
are symmetric, with the same class scales and $A=B$ already proved.

Thus both sides have even rank $r$ and a nonsingular principal
minor of order $r$ having even valuation at every inert prime.
By the principal-minor identity, the quotient of these two minors
differs from $n^{n-r}$ by a norm. But $n-r$ is odd and $n$ has
an inert prime of odd valuation. This is the final contradiction.

## Where the order assumption enters

For an odd multiple of three that is not an Eisenstein norm, the
kernel obstruction still applies. At $D=(4/3+o(1))n$ the comparison
argument still forces both signs. Indeed if only one occurred, the
two-neighbour comparison would make both supports bipartite even
without a congruence on $n/3$. The argument above therefore excludes
the interior ratios at all such orders. In the boundary case it
still proves that the perturbation on the nonbipartite side is
nilpotent modulo $1-\omega$. The final norm contradiction in
Section 3 uses $n/3\equiv-1\bmod3$, so we do not claim a strict
gap for the other orders.
