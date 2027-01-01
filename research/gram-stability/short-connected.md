# Bounded certificates for finite configurations

Consider a finite metric $(\mathcal V,d)$ with rational distances,
to be realized by ternary Hadamard matrices of common order $n$
with Hamming distances $n d(i,j)$ in fixed labels. Suppose the
graph of pairs at distance **less than** $4/3$ is connected.
There is a necessary and sufficient rational feasibility test of
bounded dimension, even if distances away from a spanning tree
are large. No bound on the ambient order is required.

For each edge $e$ of a fixed short spanning tree let $r_e$ be its
length. Reject any distance below one between distinct vertices.
Form the finite list of rectangle counts
$$
 \mathcal M_e=\{m\ge1:
 (4m/r_e-3)j^2=m^2,\quad 1\le j\le m,\quad
 j\equiv m\pmod2 \text{ for some integer }j\}.
$$
For $r_e=1$ this is $\{1,3\}$. For $r_e=a/b>1$ in lowest terms,
$4bm-3a$ is a positive divisor of $9a^3$ by the
[arithmetic test](spectrum.md). An empty list is an obstruction.

## The finite templates

Choose one $m_e\in\mathcal M_e$ for each edge, and orient each
edge. A row type records at each $e$ either a blank or a pair
$(s,\alpha)$ with $1\le s\le m_e$ and $\alpha\in\mu_3$.
Column types use the same alphabet. Choose subsets of the types
as row and column indices. Each side has size at most
$$
 \prod_e(1+3m_e).
$$
At each row-column pair $(A,B)$ prescribe values for matrices
$F_i$ indexed by $i\in\mathcal V$ by the following rules.

* If edge $i\to j$ has records $(s,\alpha)$ and $(s,\beta)$
  with the same rectangle number, prescribe
  $(F_i,F_j)_{AB}=(\alpha\bar\beta,\omega\alpha\bar\beta)$.
* On every other edge require equality at this position.

Discard inconsistent choices. The tree is connected, so each
position has either completely fixed third roots, or one common
variable in $\mathcal T\cap\mathbb Q(\omega)$, with
$\mathcal T=\operatorname{conv}\mu_3$. In particular all equality
patterns, even on pairs outside the tree, are known before solving
any equations.

## The test on a template

Choose strictly positive rational row and column masses $x_A,y_B$.
Write $R=\operatorname{diag}(x)$, $C=\operatorname{diag}(y)$
and fix a vertex $o$. Require
$$
 \begin{aligned}
 \sum_{A,B}x_A y_B[(F_i)_{AB}\ne(F_j)_{AB}]&=d(i,j)
 &&(i,j\in\mathcal V),\\
 C^{-1}-F_o^* R F_o &\succeq0,\\
 F_i C F_i^*&=F_o C F_o^*
 &&(i\in\mathcal V),\\
 (F_i-F_o)(I-C F_o^* R F_o)&=0
 &&(i\in\mathcal V).
 \end{aligned} \tag{1}
$$
These are rational equations and inequalities. They do not imply
a general decision algorithm for rational points. For two or more vertices one may reduce
the number of types beforehand by dropping the all-blank row and
column types, since their deletion keeps precisely the varying
positions and the proof below still applies.

## Necessity

By [the short-distance theorem](second-distance.md) each tree edge
is a union of $m_e$ rank-one rectangles with row sets disjoint,
column sets disjoint and common multiplier. Orient the edge to make
the multiplier $\omega$. On each rectangle factor the source entries
as $\alpha_{\rm row}\bar\beta_{\rm col}$ in third roots. This requires
no simultaneous phase normalization of the different edges.
Group the original rows and columns by their records, and take
the average on each pair of resulting groups for $F_i$.
Every changing position of the template corresponds to a constant
block in every matrix, by propagation on the tree.

Take $x_A$ equal to row counts and $y_B$ equal to column counts
divided by $n$. Let $U,V$ be the normalized group indicator matrices,
and set $H_i=X_i/\sqrt n$ and $T_i=R^{1/2}F_i C^{1/2}$.
We have $T_i=U^*H_iV$ and
$$
 H_i-H_o=U(T_i-T_o)V^* .
$$
In bases starting with $U,V$, these unitaries therefore have just
one varying corner $T_i$. Its norm is at most one. Comparing
the row Gram on that corner gives $T_i T_i^*=T_oT_o^*$.
If $D$ is the fixed block directly below the corner, comparison
against the remaining rows gives $(T_i-T_o)D^*=0$. Since
$D^*D=I-T_o^*T_o$, this proves exactly (1).

## Sufficiency

Choose $h$ clearing all mass denominators. Expand each $F_i$ to
constant subblocks of sizes $h x_A$ by $h y_B$. The expanded arrays
act by $h T_i$ on group indicators and vanish on their orthogonal
complements. Thus (1) gives precisely the hypotheses of
[the simultaneous rectangular lifting theorem](rectangular-lift.md)
at scale $h^2$. Every changing entry is a third root. Lifting all
alternatives therefore gives the required distances by the first
line of (1).

The sufficiency argument also gives a general formulation without
a short spanning tree. Use any two finite sets of types and prescribe
on each pair either a common variable in the triangle or an arbitrary
word of third roots across vertices. With this modification (1)
is necessary and sufficient for any finite metric, but this argument
only bounds the number of types in the connected case.
