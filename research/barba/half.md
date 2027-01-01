# A common basis of actual blocks

The two fields at order 85 can use **the same 42 blocks**. This
gives a construction in two stages. The second stage makes no
pairwise choices, even if no group of automorphisms is prescribed.

**Theorem.** A symmetric $(85,36,15)$ design exists if and only if
one can do the following on 85 labeled points.

1. Give 42 subsets of size 36, any two meeting in 15 points.
   Their centered incidence rows must have rank 42 both modulo
   three and modulo seven.
2. Give 36 distinct further subsets of size 36, each meeting each
   of the first 42 in 15 points.

Every family in step 1 has either at most 35 or exactly 43
individual solutions in step 2. In the latter case taking **all**
solutions gives the unique completion. Every full design admits
such a choice in step 1, even if one specified block is forbidden
in that step.

Here centering means replacing $b$ by $b-(36/85)\mathbf1^T$.
One can just reduce $b$ modulo three and $b-\mathbf1^T$ modulo
seven. In step 2 the 42 intersection equations may equally be
tested modulo 21 if the original blocks are explicitly excluded.

## 1. Once a common basis is given

Work in the zero-sum space of dimension 84. It is nondegenerate
over either field since 85 is a unit. For the 42 centered rows
the Gram matrix is

$$
21(I-J/85).
$$

Over each field their span is totally isotropic of half dimension,
hence its own perpendicular. Every additional solution belongs
after centering to both spans. Thus any two solutions intersect in
$15\bmod 21$. The only possibilities are 15 and 36, with 36
meaning the two blocks coincide. This proves automatic
compatibility and also the assertion about reducing the tests.

With 36 solutions there are already 78 compatible blocks. By the
[seven-block theorem](completion.md) they complete. Every block
of the completion outside the original 42 is one of the solutions.
There cannot be any more since the incidence Gram $21I+15J$ is
positive definite and there are only 85 points.

## 2. An elementary form of matroid intersection

We recall the two-list argument so the simultaneous selection
step can be used also for [grouped rows](divisible.md). Let a
finite set $E$ label two lists of vectors, possibly over different
fields, with rank functions $r_1,r_2$. There is a set of $a$
labels independent in both lists if and only if

$$
r_1(S)+r_2(E\setminus S)\ge a\qquad(S\subseteq E). \tag{1}
$$

Necessity follows by splitting the selected set. For sufficiency
take a largest common independent set $I$. A label outside $I$ is
a source if it can be added in list 1 and a sink if it can be
added in list 2. For $y\in I$, $x\notin I$, draw $y\to x$ if
replacing $y$ by $x$ preserves independence in list 1. Draw
$x\to y$ for list 2.

A shortest path from a source to a sink would have the form

$$
x_0,y_1,x_1,\ldots,y_b,x_b.
$$

In list 1, each $x_i$ for $i>0$ lies in the span of $I$, since
otherwise it would itself be a source. Its coefficient at $y_i$
is nonzero, and at $y_j$ for $j<i$ it is zero, or the path could
be shortened. Thus we can exchange all the $y_i$ for
$x_1,\ldots,x_b$ by triangularity and then add $x_0$. Reading the
path backwards proves independence of the very same enlarged set
in list 2. This contradicts maximal size, including when $b=0$.

Let $R$ be the labels reachable from sources. An outside label
in $E\setminus R$ is spanned in list 1 by $I\setminus R$,
since a nonzero coefficient at a reachable label would give an
edge. An outside label in $R$ is spanned in list 2 by $I\cap R$,
since it is not a sink and all its outgoing edges stay in $R$.
Consequently

$$
r_1(E\setminus R)+r_2(R)=|I|.
$$

This proves (1).

## 3. Why the rank inequality holds

Return briefly to $v=4d+1$, $d=q(q+1)/2$, $k=q^2$.
Suppose $p$ divides $d$ exactly once. For any $s$ blocks of a
partial design let $G$ have their centered rows. Then

$$
GG^T=d(I_s-J_s/v).
$$

If $u,w$ are relations among these rows modulo $p$, lift them
to integral rows. Both $uG$ and $wG$ vanish modulo $p$, so
$uGG^Tw^T$ vanishes modulo $p^2$. Dividing by $d$ shows that
the relation space is totally isotropic for $I_s-J_s/v$ modulo
$p$. All denominators here are prime to $p$.

This last form has radical dimension at most one. A totally
isotropic subspace has dimension at most half the nonsingular
dimension plus the radical dimension. Hence

$$
r_p(S)\ge\lfloor |S|/2\rfloor. \tag{2}
$$

For any two such primes, on a full design the two lower bounds
for complementary sets sum to $(v-1)/2$, since $v$ is odd.
Equation (1) gives a common basis of that size. Neither rank
can be larger by isotropy in the zero-sum space. For odd
squarefree $d$ with at most two prime divisors this selects
one basis for all the primes at once, repeating the list if
needed. The argument of Section 1 then works with
$(v-1)/2$ initial blocks and $(v+1)/2-7$ further solutions.

## 4. Omitting a prescribed block at order 85

Apply (1) to the other 84 labels. For parts of even sizes (2)
suffices. For two odd parts, a sum smaller than 42 would require
equality in (2) on both sides.

Suppose $s$ is odd and $r_p(S)=(s-1)/2$. The relation space
then has dimension $(s+1)/2$. The form $I_s-J_s/v$ must have
a radical, so $s\equiv v\equiv1\pmod p$. Its radical is the
constant line. On the zero-sum complement the form is the
ordinary dot product and has a totally isotropic subspace of
half dimension. Its determinant in the difference basis is
$s\equiv1\pmod p$. In dimension $2a$ such a split form has
determinant $(-1)^a$ times a square, as seen by extending a
basis of the isotropic subspace to a basis of the space.
Since $-1$ is a nonsquare at both three and seven, we get
$s\equiv1\pmod4$.

Two sizes congruent to one modulo four cannot sum to 84.
This proves the assertion with the forbidden block.
