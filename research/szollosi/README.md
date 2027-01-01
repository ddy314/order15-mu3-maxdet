# Sixth-root matrices from paired rows, partial columns and Fourier borders

[Problem 9 in the survey](https://arxiv.org/pdf/2610.27175v3#page=12)
asks for a matrix in $BH(2p,6)$ for every prime $p$. Here $BH(n,6)$
consists of matrices over the sixth roots of unity with row Gram matrix $nI$.

## Paired rows at order 134

An involution simultaneously permuting rows and columns can fix
at most 66 rows unless it is the identity. At equality the
[involution theorem](involution.md) solves the entire difference
part of the construction using a cubic character of $\mathbb F_{16}$.
The sum part has a corner consisting of 17 blocks of order two.
Each block is either Hadamard or all ones. We give a necessary
and sufficient condition covering both choices and a complete
example at order 14.

With all 17 blocks Hadamard, any 34 orthogonal sixth-root rows
of length 66 give 68 orthogonal rows of length 134. The remaining
rows are determined by words of length 66. For a construction
using 22 triples, a [perfect matching test](pairs.md) applies
before choosing the last twelve initial words. A first example
reaches 74 rows, the maximum with those particular 68 held fixed.

The [matched construction](modes.md) builds in a perfect matching
and reduces the remaining conditions to two matrices of order 22.
In this construction 21 compatible groups of three rows force the
last group. We give a complete example at 38 and a
[different starting array at 134](matched.md) with **80 orthogonal
rows**. Each of its 22 groups can be realized separately and four
work simultaneously. A full construction at 134 remains open here.

## Arbitrary partial columns

The [column completion theorem](completion.md) needs no symmetry.
At **every order** any $n-2$ orthogonal columns over the sixth
roots extend to a full matrix. This guarantee is sharp.

With **three missing** the [classification](triples.md) decides
both existence and the exact number of completions from $n$ and
the remaining Gram matrix. The only counts are $0,1,2,3,7,12$
up to scaling and permuting the new columns. Each occurs at
[infinitely many orders](triple-examples.md). A failed test
prevents adding even one column.

For $3\nmid n$ the existence test after the determinant condition
uses just a reduction modulo three. When the reduced Gram vanishes
at a multiple of three, four mutually unbiased bases replace that
test. A $12\times9$ example uses all four and cannot extend.

At order 134 one may therefore start with 131 columns passing
the test. The rank over $\mathbb F_4$ then gives the exact number
of completions, up to scaling and reordering new columns. Another
way to construct such columns is to choose two subspaces, over
$\mathbb F_4$ and $\mathbb F_{67}$. All sixth-root lines that
satisfy the resulting linear conditions are mutually orthogonal.

There is a way to [drop the choice over $\mathbb F_4$](frames.md).
Keep only the ordinary subspace at 67. Given the list of
individual lines, one can count and construct all solutions
by pairings and independent tests in dimensions at most eight.
The [four-coordinate argument](tetrads.md) shows why large
components reduce to complete bipartite graphs. At every
order $2m$ with $m$ odd, any two completions with the same
column span modulo $m$ are connected by changes of at most
eight new columns at a time.

For **any** number of missing columns, with $3\nmid n$ and the
determinant condition satisfied, the
[ternary lifting theorem](lifting.md) gives an exact interpretation of
the sign reduction. Any completion over $\mathbb F_3$ lifts to an
exact rational Hermitian Gram factor integral at any prescribed
finite set of primes. Through three missing columns the ternary test
decides actual completion. With four missing, a $10\times6$ example
passes it but admits just one additional sixth-root line.

## A six-row border

The [six-row construction and converse](six.md) start with the
rank of the missing part of the Gram matrix. For an abelian group
of order $m>24$ prime to three, a border of this width forces a
cyclic quotient of order four. A real character twist puts all
three exceptional frequencies in that quotient.

At order 134 take $m=64$. It suffices to choose a character $\chi$
of order four and two words whose periodic autocorrelations sum to

$$
134\,{\bf1}_{t=0}+2-8\,{\bf1}_{t\in\ker\chi},
\qquad |\widehat x(\chi)|^2\ne3.
$$

The note gives the border explicitly and works out examples at
orders 22 and 38. The length-64 pair remains to be found.

## An eight-row border

The [survey's Appendix C](https://arxiv.org/pdf/2610.27175v3#page=22)
points to 106. [Schumer, Theorems 1.1, 1.2 and 5.1](https://hexagonmath.org/pdf/2612.04056v1)
reports 106 and 118 and proposes an eight-row border for 134.
His sufficient hypothesis at each of four exceptional frequencies is a
pair of squared moduli $(4,4)$.

The construction below also allows $(1,7)$ and $(7,1)$. Its key step
is to change the character basis on an affine line of three frequencies
by a quadratic phase. We give the full border and
[four inequivalent examples at order 26](examples.md). For the
two-circulant core over $G=\mathbb F_3^2\times C_7$ we obtain a
[necessary and sufficient condition](criterion.md) for *any* eight-row
border. Exactly two types of Fourier data are allowed. Finding a core
with these data at order 134 remains open here.

We use the two-circulant form of [Czifra, Matolcsi and Szöllősi,
equations (14)–(15)](https://arxiv.org/pdf/2511.11230#page=9),
with both circulants developed over the same abelian group.

### The construction

Write $z=e^{\pi i/3}$, $\omega=z^2$ and $\mu_6=\langle z\rangle$.
For a finite abelian group $G$ of order $m$ put $n=2m+8$. Use the convention

$$
\widehat x(\chi)=\sum_{g\in G} x(g)\chi(g).
$$

**Theorem.** Let $x,y:G\to\mu_6$. Suppose four distinct characters
$\chi_0,\chi_1,\chi_2,\rho$ take values in $\mu_3$, with
$\chi_j=\eta\lambda^j$ for $\eta=\chi_0$ and $\lambda$ of order three.
Assume the following values.

| Frequency | $\lvert\widehat x\rvert^2$ | $\lvert\widehat y\rvert^2$ |
|---|---:|---:|
| $\chi_0$ | 1 | 7 |
| $\chi_1$ | 4 | 4 |
| $\chi_2$ | 7 | 1 |
| $\rho$ | 4 | 4 |

At every other character require $|\widehat x|^2+|\widehat y|^2=n$.
Then $BH(n,6)$ is nonempty.

### Normalization

We first arrange the actual Fourier values at the four characters,
in table order, to be

$$
(-1,2,2-3z,2),\qquad (2-3z,2,-1,2).
$$

Here is why this costs no extra hypothesis. Write $x(g)=s_g\omega^{r_g}$
with $s_g\in\{\pm1\}$, and set $\delta=1-\omega$. In the Eisenstein
ring $\delta^2=-3\omega$. For $\chi(g)=\omega^{\ell(g)}$ put
$S=\sum s_g$, $R=\sum s_g r_g$ and $v=\sum s_g g\in G$. Then

$$
\widehat x(\chi)\equiv S-\delta(R+\ell(v))\pmod{3}.
$$

The norm 4 at $\rho$ implies $3\nmid S$. Negate the word if necessary
so that $S\equiv2\bmod3$. A translation and a common phase multiply
the transform by $\omega^e\chi(b)$. Taking $b=-t v$ and $e=-t R$
where $tS\equiv1\bmod3$ makes every cubic-character coefficient
congruent to 2 modulo 3. For $a+bz$ the norm is $a^2+ab+b^2$.
At norms 1, 4 and 7 in this residue class the only possibilities
are respectively $-1$, $2$, and the conjugate pair $2-3z,-1+3z$.
This follows at once from $(2a+b)^2+3b^2=4N$.
Replacing $x(g)$ by $\overline{x(-g)}$ conjugates the transform
without changing any individual energy. Apply this argument separately
to each word.

### Core and exceptional subspace

Form $X_{g,h}=x(h-g)$ and $Y_{g,h}=y(h-g)$ from the normalized
words and set

$$
M=\begin{pmatrix}X&Y\\Y^*&-X^*\end{pmatrix}.
$$

Each character column diagonalizes both circulants. On the two copies
of the same character $\chi$ the matrix is

$$
A_\chi=
\begin{pmatrix}
a&b\\\overline b&-\overline a
\end{pmatrix},\qquad
a=\widehat x(\chi),\quad b=\widehat y(\chi).
$$

Thus both Gram matrices of $M$ equal $nI-2mP$, where $P$ projects
onto the eight-dimensional space of the four exceptional characters
in the two copies.

For $\lambda(g)=\omega^{u(g)}$ and $s,t\in\mathbb F_3$, define

$$
f_{s,t}(g)=\eta(g)\omega^{(s+t)u(g)-u(g)^2}.
$$

These are cubic-root columns. For fixed $s$ they are an orthogonal
basis of the line subspace, each of squared length $m$. Indeed

$$
f_{s,t}=\frac1{i\sqrt3}\sum_{j=0}^2
\omega^{(j-t-s)^2}\chi_j,
$$

by completing the square and using $1+2\omega=i\sqrt3$.

Let $B(c,d)$ have eight columns, numbered from zero. A superscript
indicates the copy, with zero in the other copy. The column order is

$$
\rho^+,\ \rho^-,\
f_{c,0}^+, f_{c,1}^+, f_{c,2}^+,\
f_{d,0}^-, f_{d,1}^-, f_{d,2}^-.
$$

Build each border by replacing each indicated pair of columns $a,b$
of the corresponding basis by $a+z^e b,\ a-z^e b$, in that order.

| Border | Basis | Pairs in order | Corresponding exponents $e$ |
|---|---|---|---|
| $U$ | $B(0,2)$ | $(0,5),(2,1),(3,6),(4,7)$ | $0,0,1,2$ |
| $V$ | $B(1,1)$ | $(0,5),(2,1),(3,7),(4,6)$ | $0,0,-1,-1$ |

Every pair visits opposite copies. Thus $U,V$ have sixth-root
entries, $U^*U=V^*V=2m I_8$ and $UU^*=VV^*=2mP$.

### Corner and Gram identity

Put $W=V^*MU/(2m)$. Below each digit $j$ denotes $z^j$.
The rows of $W$ are

```
00030212
00033545
00304023
33034023
41115404
03002104
03005431
14445404
```

For a direct check of this small multiplication, let $D_U,D_V$ be the
two pair replacements above expressed in the standard basis, so
$U=B(0,2)D_U$ and $V=B(1,1)D_V$. The matrix
$L=B(1,1)^*M B(0,2)/m$ has first block $A_\rho$, zero cross blocks,
and the following entries in the remaining block for
$r,t=0,1,2$ and copies $a,b\in\{+,-\}$.

$$
L_{(a,r),(b,t)}=
\frac13\sum_{j=0}^2
\omega^{(j-t-s_b)^2-(j-r-1)^2}(A_{\chi_j})_{ab},
\qquad (s_+,s_-)=(0,2).
$$

This uses only the three displayed Fourier values on each side.
For example $L_{(+,0),(+,0)}=(-\omega^2+2\omega+2-3z)/3=0$.
Now $W=D_V^* L D_U/2$ gives the eight rows above with $z^2=z-1$.
In particular the corner has the required alphabet.

Finally set

$$
H=\begin{pmatrix}-W^*&U^*\\V&M\end{pmatrix}.
$$

The lower diagonal block of $HH^*$ is $2mP+nI-2mP=nI$.
The lower left block vanishes since $VW=PMU=MU$.
On the range of $P$ one has $M^*M=8I$, so
$W^*W=U^*M^*PMU/(2m)=8I$. This gives the upper block $nI$
and proves the theorem.

The [examples](examples.md) use this border as printed. The
[converse](criterion.md) also supplies a second corner for completing
a given core without conjugating either word separately.
