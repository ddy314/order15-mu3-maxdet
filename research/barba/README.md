# Barba equality from partial designs and root lattices

[Problem 5 of Egan et al.](https://arxiv.org/pdf/2610.27175v3#page=11)
asks whether the real Barba bound is attained whenever $2v-1$ is a
square. Write $\sqrt{2v-1}=2q+1$. The following results apply to
all integers $q\ge2$, without a symmetry assumption.

**Completion.** Take $k$-subsets of a labeled $v$-set with every two
meeting in exactly $\lambda$ points. Any $v-7$ such subsets extend to
a symmetric design. The guarantee is sharp in the family. The
[completion proof](completion.md) also gives an exact test with eight
missing blocks, and counts the completions with at most seven missing
at order 85.

| Order $v$ | $k$ | $\lambda$ | $d=k-\lambda$ | Enough blocks | Number of completions at that threshold |
|---:|---:|---:|---:|---:|---|
| 85 | 36 | 15 | 21 | 78 | One or two, decided by rank modulo three |
| 145 | 64 | 28 | 36 | 138 | One per admissible extension of the given residues |

**Local integrality.** Keep any partial design fixed. Ask for an
exact rational Gram factor whose denominators avoid any prescribed
finite set of primes. The [local criterion](local.md) reduces this
to primitivity of one vector. Through eight missing blocks it is
equivalent to actual completion. With nine missing it can pass even
when only one more block is possible. A 25-point example proves
this by three congruences.

**Construction.** In the zero-sum space modulo $d$, start with a
self-dual subgroup on which the quadratic form $\sum x_i^2/2$
vanishes. All blocks whose centered residues lie in this subgroup
already have the right intersections. Alternatively [recover the
whole simplex from the roots](roots.md) of the associated lattice.
This uses a connected spanning set of roots and one residue check.
At 145 the ordinary simplex scaled by six shows why the residue matters.

These are written proofs. They do not supply the 78 or 138 blocks,
or decide equality at either open order.

## From signs to designs

By [Browne et al., Theorem 12](https://arxiv.org/pdf/2104.06756#page=10),
an equality matrix $X$ can be normalized to have
$XX^T=X^TX=(v-1)I+J$. Row operations of this kind preserve the
column Gram and conversely. Thus $X$ commutes with $J$ and, after
a global sign, every line sum is $2q+1$. For $A=(J-X)/2$ this gives

$$
v=2q^2+2q+1,\qquad k=q^2,\qquad
\lambda=q(q-1)/2,\qquad d=q(q+1)/2,
$$

$$
A^TA=AA^T=dI+\lambda J,\qquad
A\mathbf1=A^T\mathbf1=k\mathbf1.
$$

Conversely, $v$ incidence columns of weight $k$ meeting pairwise
in $\lambda$ positions have the indicated column Gram.
For $X=J-2A$ this gives $X^TX=(v-1)I+J$ and therefore equality.

## A consequence at 85

The subgroup viewpoint also explains why an order-17 automorphism
is impossible. Suppose it acts on the design. On points and blocks
the permutations are similar via $X$. If $f$ points are fixed,
the restriction of $X$ to them and one moving block orbit consists
of 17 identical columns. It has squared operator norm $17f\le169$.
As $17\mid f$, there are five free point orbits.

The centered blocks span a self-dual subspace of the zero-sum space
over $\mathbb F_3$ by [Section 2 of the proof](completion.md).
This subspace is invariant. Averaging the 17 powers of the permutation
is a self-adjoint projection, so its fixed part is self-dual in the
fixed space. Indeed a fixed vector pairs with every vector just as
it pairs with its average. The fixed space is the zero-sum space
on five orbit values with dot product multiplied by 17. Its
determinant is $17^4\cdot5$, a nonsquare modulo three. A split
four-dimensional form has square determinant, a contradiction.
