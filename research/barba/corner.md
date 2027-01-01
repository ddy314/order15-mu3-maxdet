# A rectangular design forces the missing Hadamard matrix

Let $q=2t$ be even, $k=q^2$, $v=2q^2+2q+1$, and set

$$
\lambda=q(q-1)/2,\quad d=k-\lambda,\quad
m=q(q+2),\quad e=m/4=t(t+1),\quad
\alpha=t^2-1,\quad \mu=d-1=e+\alpha .
$$

Use **rows** for blocks. Separate a point, the $k$ points of one
block avoiding it, and the other $m$ points. We construct all
$m+1$ blocks avoiding the chosen point and ask how to recover
the $k$ blocks through it. The following is the arrangement
of the incidence matrix.

$$
A=\begin{pmatrix}
0&\mathbf1^T&0\\
\mathbf1&U&R\\
0&P^T&Z
\end{pmatrix}. \tag{1}
$$

Our extra hypothesis concerns only the given rows. We take a
$k\times m$ binary matrix $P$ with row sums $\mu$, column sums
$\lambda$, and a binary matrix $Z$ of order $m$ with line sums
$d$, satisfying

$$
PP^T=eI+\alpha J,\qquad P^TP+ZZ^T=dI+\lambda J. \tag{2}
$$

Thus $P$ is a rectangular $2$-$(k,\lambda,\alpha)$ design when
$\lambda>1$. The first and last block rows of (1) have weight
$k$ and mutual intersection $\lambda$. We give
[explicit inputs](corner-examples.md) at orders 85 and 145.

**Theorem.** For these inputs the completions, with the new
rows labeled, are in bijection with the binary matrices $R$ of
size $k\times m$ having row sums $\mu$, column sums $\lambda$ and

$$
R^TR=dI+\lambda J-Z^TZ,\qquad
R Z^T P^T\equiv0\pmod e. \tag{3}
$$

The missing corner is forced by

$$
\boxed{U=\lambda J-R Z^T P^T/e.} \tag{4}
$$

In every completion $J-2U$ is a regular Hadamard matrix of order
$k$ and line sum $q$. No symmetry of a completion is assumed.
The initial condition (2) restricts the construction. We do not
claim that every Barba design admits this choice of a point and
block.

There is a second way to use the theorem, with **individual** rows
of $R$ and only linear tests after fixing one submodule. All rows
passing those tests fit together. Here are the sizes.

| $v$ | Given rows | Length of a row to find | Weight $\mu$ | Divisor in (3) | Modulus for compatibility | Enough new rows |
|---:|---:|---:|---:|---:|---:|---:|
| 85 | 49 | 48 | 20 | 12 | 3 | 29 |
| 145 | 81 | 80 | 35 | 20 | 4 | 57 |

## 1. Recovering a single block

Take any further row $(c,u,r)$ with $u,r$ of lengths $k,m$.
Meeting the first block gives $\sum u_i=\lambda$, so that
$\sum r_i=d-c$. The remaining intersections require

$$
uP+rZ^T=\lambda\mathbf1^T. \tag{5}
$$

Summing gives $\mu\lambda+d(d-c)=m\lambda$, hence $c=1$.
Multiplication by $P^T$ gives (4) row by row since $\mu-\alpha=e$.

For a row $r$ of weight $\mu$ define $r_0=r-(\mu/m)\mathbf1^T$.
The necessary and sufficient tests on such a binary row are

$$
r_0 Z^T Z=t^2 r_0,\qquad rZ^T P^T\equiv0\pmod e . \tag{6}
$$

Indeed on the zero-sum space $ZZ^T$ has eigenvalue $d-e=t^2$
on the image of $P^T$ from the zero-sum space in dimension $k$,
and $d$ on $\ker P$, by (2). It is invertible there. Thus the
first test says exactly that $r_0 Z^T$ lies in the indicated
image, viewed as rows. This is the centered part of (5), and the
constant parts match by the sum equation. The unique solution is

$$
u=(\lambda/k)\mathbf1^T-r_0Z^TP^T/e
  =\lambda\mathbf1^T-rZ^TP^T/e .
$$

For two rows satisfying the first test, the induced map on their
centered parts scales inner products by $t^2/e$. Hence

$$
u u'^T=\frac{\lambda^2}{k}
       +\frac{t^2}{e}\left(r r'^T-\frac{\mu^2}{m}\right)
       =\lambda+\frac{t^2}{e}(r r'^T-\mu). \tag{7}
$$

Taking the same row twice gives $uu^T=\lambda=\sum u_i$.
The congruence in (6) makes $u$ integral. Since
$\sum_i u_i(u_i-1)=0$, every entry is zero or one. This is
why no inequalities on the entries of (4) are needed.

## 2. Recovering the whole corner

For different new rows (7) shows that the required intersection
$1+uu'^T+rr'^T=\lambda$ is equivalent to $rr'^T=\alpha$.
It then gives $uu'^T=\lambda-t^2$. Thus a completion forces

$$
RR^T=eI+\alpha J,\qquad UU^T=t^2 I+(\lambda-t^2)J.
$$

Both rectangles have their prescribed column sums, since a
completed incidence matrix has column sums $k$. For example
$AA^T=dI+\lambda J$ and $A\mathbf1=k\mathbf1$ imply
$A^T\mathbf1=k\mathbf1$ by invertibility. The same equations
give $A^TA=dI+\lambda J$, so (3) follows on the last $m$ columns.
The displayed Gram for $U$ gives the regular Hadamard assertion.

Conversely suppose (3) and the line sums hold. Away from the
constant line $R^TR$ is $e$ times the projection onto the
$t^2$-eigenspace of $Z^TZ$, of dimension $k-1$, by (2).
Thus the rows satisfy (6) and $RR^T$ acts by $e$ on the
zero-sum space in dimension $k$. On the constant line it acts
by $\mu\lambda=e+k\alpha$. This proves the required row
intersections, and (4) completes the proof.

## 3. Eliminating the pairwise intersection tests

Suppose $r,r'$ pass (6). Integrality in (7) and
$t^2/e=t/(t+1)$ imply

$$
rr'^T\equiv\mu\pmod{t+1}.
$$

For $t\ge2$ fix a residue row $a$ modulo $t$ with
$aa^T\equiv-1$, and a submodule $L\subseteq a^\perp$ with every
dot product on $L$ zero modulo $t$. Collect all binary rows of
weight $\mu$ passing (6) with

$$
r\bmod t\in a+L . \tag{8}
$$

Any two collected rows have $rr'^T\equiv-1\equiv\mu\bmod t$.
Combining gives $rr'^T\equiv\mu\bmod e$. Since
$0\le rr'^T\le\mu<2e$, the only possibilities are $\mu$
for equal rows and $\mu-e=\alpha$ for distinct rows.
Conversely, for any compatible family take one residue as $a$
and span all differences from it to obtain such an $L$.
This works also over $\mathbb Z/4$ at order 145.

The [completion theorem](completion.md) therefore makes $k-7$
collected rows sufficient for a completion. There is no need
to select a compatible subset. The tests on each row, besides
being binary of fixed weight, are linear equations or membership
in the prescribed translate of a submodule.

## 4. Constructing in the opposite direction

One can choose $P,R$ first, each satisfying the line sums and
rectangular Gram in (2), and start with **any** regular Hadamard
matrix $B$ of order $k$ with line sum $q$. Put $C=J-2P$,
$T=J-2R$. Then $CC^T=TT^T=mI$. The last sign corner $D=J-2Z$
must satisfy

$$
D=\frac{2qJ-C^T B^T T}{m}+V,\qquad
V^TV=(v-1)(I-T^TT/m),\quad VV^T=(v-1)(I-C^TC/m). \tag{9}
$$

Here $V$ is $\sqrt{v-1}$ times an isometry from $\ker T$ onto
$\ker C$, extended by zero. These spaces both have dimension
$2q$, namely 12 or 16 in the two cases of the table.

To verify this, the cross Gram equations for (1) in signs are
$BC+T D^T=2J$ and
$B^T T+C D=2J$ on the other side. The latter fixes the
projection of $D$ onto the row space of $C$ exactly as in (9).
The former fixes its restriction to the row space of $T$.
The remaining Gram on the two kernels gives the conditions on $V$.
Conversely the first term of (9) acts by $q$ on constants and
as $-C^T B^T T/m$ on the zero-sum space. On the row space of $T$
it scales lengths by $q$ and on $\ker T$ it vanishes. This proves
the required Gram identities together with the equations for $V$.
Every row of $D$ then has squared length $m$, since
$DD^T=(v-1)I-C^TC$. Thus any choice in (9) making the entries
odd integers makes them signs automatically.
