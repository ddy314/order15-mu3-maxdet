# Rational approximation at fixed diagonal on the complex Grassmannian

Write $K=\mathbb Q(\omega)$, $\omega=e^{2\pi i/3}$, and fix integers
$0<r<m$ with $\alpha=r/m\ne1/2$. Let
$$
 \mathcal P=\{P=P^*=P^2\in\mathbb C^{m\times m}:
                          P_{ii}=\alpha\text{ for all }i\}.
$$

**Theorem.** Given any $P\in\mathcal P$, any positive diagonal matrix $D_0$
and any tolerance, one can approximate $P,D_0$ simultaneously by $Q,D$ with
$$
 Q\in\mathcal P,\quad D\ \text{positive rational diagonal},\qquad
 D^{-1/2} Q D^{1/2}\in K^{m\times m}.
$$
In particular the diagonal constraints and projection identity are exact
throughout the approximation.

**Application.** For a candidate $m,j$ of the [short distance theorem](spectrum.md) put
$r=(m-j)/2$, $d=m/j$ and $\mathcal T=\operatorname{conv}\mu_3$. Here
$0<r<m/2$. Whenever the finite system
$$
 P\in\mathcal P,\qquad dP_{ij}\in\operatorname{int}\mathcal T
       \quad(i\ne j)
 \tag{1}
$$
is feasible over the reals and complexes, the exact normalized distance
$4m/(d^2+3)$ is attained. Indeed use the theorem at $D_0=I$ and
$L=2Q-I$ in the [weighted involution construction](large-spectrum.md),
Section 1. Conversely any
weighted rational witness with strict triangle inequalities gives (1).
For each off-diagonal pair take the direction in which diagonal conjugation enlarges
the modulus, using invariance of the triangle under conjugation and the
fact that the origin is interior. The same argument gives the weak
inequalities from any exact solution. Thus real feasibility with strict
inequalities and infeasibility with weak inequalities both give
decisive tests by real quantifier elimination. The remaining case is a
real feasible locus confined to the boundary. The
[square construction](projection-squares.md) sharpens the
positive result by removing the weights altogether.

## 1. A starting point and rotations preserving the arithmetic

A projection in $\mathcal P$ with the asserted arithmetic exists.
Start with a diagonal list of $m$ copies of $\alpha$. Merge two
nonintegral values $a,b$ into $c=a+b-e,e$, where $e=0$ for
$a+b\le1$ and $e=1$ otherwise. Repeat to obtain zeros and ones,
since the sum is integral. Use these as a diagonal projection and
reverse the steps. A coordinate with diagonal $e$ has no off-diagonal
entries by idempotence. In a reversal rotate the two coordinates by
a real orthogonal matrix whose first column is
$(\sqrt z,\sqrt{1-z})^T$, $z=(a-e)/(c-e)\in(0,1)$. This gives the
desired diagonal entries. If the coordinate carrying $c$ had weight
$w$ in $D$, use $wz,w(1-z)$ for the two new weights. Every old
cross entry to the first coordinate acquires a factor $\sqrt z$ or
$\sqrt{1-z}$ and the new cross entry is
$(c-e)\sqrt{z(1-z)}$. Conjugation by the weights gives entries in
$K$ as required.

Call the graph with edges $ij$ where $i\ne j$ and $P_{ij}\ne0$ its
support graph. The starting point can be made connected. For two
vertices in distinct components the associated two by two principal
block is $\alpha I$, so every two-coordinate unitary conjugation
preserves the diagonal. Choose a small nontrivial mixing rotation.
It retains the old edges and joins the components since every vertex
has a neighbour by $0<\alpha<1$. It can preserve the arithmetic for
the *same* $D$. Take a Hermitian matrix $H$ on these coordinates
with the two off-diagonal entries $\sqrt{D_{ii}D_{jj}}$ and all
other entries zero, and use
$$
 U=(I+\sqrt{-3}\,tH)(I-\sqrt{-3}\,tH)^{-1}
 \tag{2}
$$
for small nonzero rational $t$. Indeed the weighted version of $H$
has rational entries and $\sqrt{-3}\in K$.

For any $P$ let $H_{ij}(P)$ retain just its two entries $ij,ji$,
zeroing the rest. We shall use the flows
$$
 P\longmapsto e^{it H_{ij}(P)}P e^{-it H_{ij}(P)}
 \tag{3}
$$
and the diagonal unitary conjugations. In (3) the principal two by two
block is $\alpha I+H_{ij}(P)$ there, so this block stays fixed.
In particular these are flows with the indicated fixed generator along
each trajectory, and preserve $\mathcal P$. Formula (2) for
$H=H_{ij}(P)$ gives a dense set of rotations of this kind preserving
the arithmetic. On the two coordinates the eigenvalues of $H$ are
$\pm |P_{ij}|$, and the angles $2\arctan(\sqrt3\,t|P_{ij}|)$ are
dense modulo $2\pi$ as rational $t$ varies when $P_{ij}\ne0$.
The zero case acts trivially. The same argument for $H=E_{ii}$
approximates all diagonal conjugations. Thus any finite composition
of the continuous flows can be approximated by arithmetic ones, by
continuity, keeping $D$ fixed.

## 2. The connected part is connected

Let $\mathcal P_c$ denote the projections with connected support graph.
We give a direct path connectedness proof. For an $r$ by $m$ complex
matrix $V$, impose full row rank and
$$
 \operatorname{rank} V_S>\alpha |S|
       \qquad(\varnothing\ne S\subsetneq\{1,\dots,m\}),
 \tag{4}
$$
where $V_S$ retains the columns in $S$. These conditions give a path
connected space. On the complex line joining any two such matrices,
each failure set is finite by choosing a minor nonzero at one endpoint.

If $V$ has orthonormal rows and $P=V^*V\in\mathcal P$, the trace of
$V_S V_S^*$ is $\alpha |S|$ and $0\le V_S V_S^*\le I$. Equality
of this trace with the rank holds exactly when $V_S V_S^*$ is a
projection, equivalently when $P_{S,S^c}=0$, by taking the trace of
$V_S V_S^*(I-V_S V_S^*)$. Thus (4) is precisely connectivity here.

For arbitrary $V$ satisfying (4), minimize
$$
 g_V(x)=\log\det(V\operatorname{diag}(e^{x_i})V^*),
                  \qquad x\in\mathbb R^m,\quad \sum x_i=0.
$$
By Cauchy–Binet the determinant is the sum over column bases $B$
of $|\det V_B|^2\exp(\sum_{i\in B}x_i)$. For nonzero $x$ of sum
zero, the largest basis sum is positive. In decreasing order of the
$x_i$, form a greedy basis by taking a column whenever independent
of those already taken. It then contains $\operatorname{rank}V_{[k]}$
elements of each prefix $[k]$. Its sum is
$$
 \sum_{k=1}^{m-1}(x_k-x_{k+1})
     (\operatorname{rank}V_{[k]}-\alpha k)>0.
$$
Using $-x$ also gives a negative basis sum. It follows that $g_V$ is
coercive by compactness of the unit sphere, and strictly convex since
its second directional derivative is a positive weighted variance of
the basis sums for the direction. Its unique minimizer depends
continuously on $V$, by the implicit function theorem.

At that minimizer let $W=V\operatorname{diag}(e^{x_i/2})$. The
gradient coordinates of $g_V$ are the diagonals of
$W^*(WW^*)^{-1}W$, so they are constant and equal to $\alpha$.
This projection lies in $\mathcal P_c$ by (4), as column scaling and
row normalization preserve the ranks. The construction fixes already
balanced row spaces. Hence $\mathcal P_c$ is the continuous image of
a path connected space. It is dense in $\mathcal P$ by the
arbitrarily small component-joining rotations of Section 1.

## 3. The rotations have a single orbit on the connected part

All flows in Section 1 with generators $H_{ij}(P)$ or $E_{ii}$
preserve connectivity. For a nontrivial pair rotation the edge
$ij$ persists, and any separation with both $i,j$ on the same
side would also have existed before the rotation.

Every orbit in $\mathcal P_c$ contains a point with full off-diagonal
support and
$$
 \Re(P_{ij}P_{jk}P_{ki})\ne0
           \qquad\text{for every triple of distinct indices}.
 \tag{5}
$$
Indeed for a path $i,j,k$ a small rotation on $ij$ creates the
edge $ik$ if missing. Repeating gives full support, retaining all
previous edges. For a failing triple $i,j,k$, use
$$
 \sum_{a\ne j,k}\Re(P_{aj}P_{jk}P_{ka})
          =(1-2\alpha)|P_{jk}|^2\ne0.
$$
Some $a$ gives a nonzero real part. Rotating $i,a$ through a
quarter turn exchanges those coordinates up to phases. Thus the
real part in question is nonzero at that angle. It is a trigonometric
polynomial in the angle, so an arbitrarily small rotation makes it
nonzero while keeping all previously secured conditions.

Here is the infinitesimal calculation at a point satisfying (5)
with full support. Work in the smooth manifold of rank $r$ Hermitian
projections. Its tangent space consists of Hermitian matrices $V$
with $PV+VP=V$, equivalently
$$
 V=i[H,P],\qquad H=H^*.
$$
These statements follow immediately in coordinates splitting the
image and kernel, where tangent matrices have just the two
off-diagonal blocks. Local coordinates are graphs of linear maps
from the image to its orthogonal complement.

For a smooth real function $f$ on the ambient Hermitian matrices take
its gradient $H_f$ for the real trace inner product and put
$X_f=i[H_f,P]$. On the tangent space the operation that takes the
differential to $X_f$ is a linear isomorphism from cotangent to
tangent space. Indeed the differential vanishes there exactly when
$H_f$ is block diagonal in the image-kernel splitting. Diagonal
functions $g_i=P_{ii}$ correspond to the diagonal phase rotations.
Their differentials have span of dimension $m-1$ on $\mathcal P_c$,
since the only real diagonal matrices commuting with a connected
$P$ are scalar. Thus $\mathcal P_c$ is a smooth level set there,
of codimension $m-1$.

For $f_{ij}=|P_{ij}|^2$, the gradient is $H_{ij}(P)$, so its field
gives (3). Two fields satisfy
$$
 [X_f,X_g]=X_{X_f g},\qquad
 [X_f,X_g]=D X_g[X_f]-D X_f[X_g].
$$
For clarity, differentiating $X_f g=\operatorname{tr}(H_g i[H_f,P])$
gives its gradient
$$
 D H_g[X_f]-D H_f[X_g]+i[H_g,H_f].
$$
Taking $i$ times its commutator with $P$ gives the displayed identity
by the commutator Jacobi identity. In particular
$$
 X_{f_{ij}} f_{jk}
    =2\Im(P_{ij}P_{jk}P_{ki}).
$$
The fields of the $f_{ij}$ and their first brackets are tangent to
the fixed-diagonal set, as are the diagonal rotations.

Their span fills this tangent space. Indeed consider a tangent
vector $V$ of the full projection manifold annihilated by the
differentials of all $g_i$, $f_{ij}$ and all the imaginary triangle
products. It has zero diagonal and
$V_{ij}=i b_{ij}P_{ij}$ for real $b_{ij}=-b_{ji}$. By (5),
$$
 b_{ij}+b_{jk}+b_{ki}=0.
$$
Thus $b_{ij}=a_i-a_j$ for some real $a_i$. These vectors are exactly
the $m-1$ dimensional space of infinitesimal diagonal conjugations.
The differentials therefore have rank equal to the dimension of
$\mathcal P_c$. The isomorphism above proves the span claim.

Finally, the span of velocities at this point of paths obtained by
compositions of the allowed rotations contains these brackets.
Indeed conjugating the flow of one field by a fixed time of another
gives such a path. Differentiating its initial velocity with respect
to that fixed time at zero gives their bracket up to sign, still
in the same finite-dimensional linear span. Choose paths giving a
basis of velocities and compose their local transformations with
independent times. The inverse function theorem shows the orbit
contains a neighbourhood of the point. Translating that neighbourhood
by the flows shows the orbit is open throughout. Every orbit in
$\mathcal P_c$ is therefore open, and Section 2 gives a single orbit.

## 4. Conclusion

The arithmetic starting point in Section 1 can now approximate every
point in $\mathcal P_c$, hence every point in $\mathcal P$, keeping
its original $D$ fixed. Multiplying the entries of $D$ independently
by squares of nonzero rationals preserves the field condition by
rational diagonal conjugation. Such choices approximate any positive
diagonal $D_0$. This proves the theorem.
