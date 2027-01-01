# Four inequivalent examples at order 26

Use the [construction and ordering of the border](README.md).
Take $G=\mathbb F_3^2$ with lexicographic coordinates $(a,b)$, and
$\chi_j(a,b)=\omega^{jb}$, $\rho(a,b)=\omega^a$. Use the exponent words

| Case | $x$ | $y$ |
|---|---|---|
| A | 023543301 | 042544300 |
| B | 034552312 | 042544300 |
| C | 043503321 | 044540302 |
| D | 053513331 | 051533355 |

For a direct check, list the nine transforms in lexicographic order
of $(h,j)$ for the character $\omega^{ha+jb}$. All four cases start
with the following six values in each word.

$$
\begin{aligned}
\widehat x &: (-1,\,2,\,2-3z,\,2,\,-1+3z,\,2+3z),\\
\widehat y &: (2-3z,\,2,\,-1,\,2,\,2+3z,\,-1+3z).
\end{aligned}
$$

The last three values are

| Case | $\widehat x$ at $h=2$ | $\widehat y$ at $h=2$ |
|---|---|---|
| A | $(-4+3z,2-3z,5-3z)$ | $(-4+3z,5-3z,2-3z)$ |
| B | $(-1-3z,2-3z,2+3z)$ | $(-4+3z,5-3z,2-3z)$ |
| C | $(-1-3z,5,-1)$ | $(-1-3z,-1,5)$ |
| D | $(2-3z,2+3z,-1-3z)$ | $(2+3z,2-3z,-1-3z)$ |

The five ordinary norm pairs sum to 26. Applying the theorem gives
four matrices at this known order. We use the words as printed,
since the four exceptional coefficients already have the desired phases.

## Distinguishing the four matrices

Let $Z$ be the entrywise square of $H$. The number
$\lVert ZZ^*\rVert_F^2=\lVert Z^*Z\rVert_F^2$ is invariant under
row and column permutations, row and column phase scalings, transposition
and conjugation. In the following check, partition $ZZ^*$ into blocks
of sizes $8,9,9$. The table gives the **squared** Frobenius norms of the
blocks, which have the form

$$
\begin{pmatrix}10240&b&c\\ b&d&e\\c&e&d\end{pmatrix}.
$$

| Case | $b+c$ | $d$ | $e$ | $10240+2(b+c+d+e)$ |
|---|---:|---:|---:|---:|
| A | 3600 | 6588 | 3564 | 37744 |
| B | 4896 | 8316 | 5724 | 48112 |
| C | 3600 | 8532 | 6156 | 46816 |
| D | 2304 | 7452 | 6588 | 42928 |

For instance, if two exponent rows differ modulo three in multiplicities
$(a_0,a_1,a_2)$, their contribution is
$(a_0-a_2)^2-(a_0-a_2)(a_1-a_2)+(a_1-a_2)^2$.
Summing this expression over rows in the indicated blocks gives the
table, counting ordered pairs, including the diagonal. The four totals
are distinct.

## Comparison with the character border

Call two rows a sign pair if their entrywise quotients all belong to
some $\{c,-c\}$. Equivalently, their exponent difference is constant
modulo three. Row counts and column counts of sign pairs are invariant
under the operations above, with transposition interchanging the counts.

Every matrix built by [Schumer's Theorem 5.1](https://hexagonmath.org/pdf/2612.04056v1#page=8)
has at least four sign pairs of rows and four of columns. His border
columns are paired by a sign in one copy. In the corner product
$V^*MU$ each pair of border columns meets in exactly one character,
because the two involutions act regularly together on the four
characters. Changing either sign only preserves or negates each entry.
This gives the four adjacent sign pairs in the top rows and in the
left columns.

In each of A–D there are at most two sign pairs of rows. To verify
this, number rows and columns from zero in block order. From each
exponent row subtract its entry in column zero and reduce modulo
three. For all four matrices the only nonsingleton classes of rows
agreeing on columns 0 through 7 are

$$
(0,1,2,3),\quad(4,5,6,7),\quad(10,21),\quad(14,20),\quad(15,25).
$$

On columns $8,9,10$ the first two classes give, in order,
$000,000,022,022$ and $001,220,121,202$.
The remaining pairs are distinguished already by columns $8,11$.

| Case | Rows 10 and 21 | Rows 14 and 20 | Rows 15 and 25 |
|---|---|---|---|
| A | 21, 22 | 12, 10 | 20, 10 |
| B | 02, 22 | 12, 10 | 11, 10 |
| C | 10, 22 | 12, 10 | 20, 21 |
| D | 21, 01 | 12, 10 | 20, 21 |

Consequently none of A–D is equivalent to an output of that
construction, even allowing transposition and conjugation. This
comparison does not classify all of $BH(26,6)$.
