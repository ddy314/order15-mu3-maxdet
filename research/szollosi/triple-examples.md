# Examples for all three-column counts

Use the [three-column classification](triples.md). Digits represent
powers of $z=e^{\pi i/3}$. As there, $\omega=z^2$, $\tau=2z-1$ and
$D=nI-PP^*$. The only identifications are permutations and sixth-root
scalings of new columns.

## Two different answers in a single matrix of order seven

Here is a $BH(7,6)$, written with the last three columns separated.

```
0000 005
3355 011
0324 024
3042 024
0241 042
2014 042
4422 050
```

The columns have Gram $7I$ by $z^2=z-1$. If we delete the last
three columns their row sums vanish modulo $3-z$, by substituting
$z=3$ modulo seven. Thus the count is two. The other choice of
these columns, given by the unitary in Section 4 of the proof, is

```
223
433
024
024
042
042
232
```

The two completions differ even after allowing permutations and
scalings of the last three columns. If we instead delete the first
three columns of the full matrix the count is one. Indeed on those
columns the three-row minors on rows $(1,3,4)$ and $(1,3,6)$
have norms 4 and 7 respectively. The coprime norms force every
change of basis to be integral by Cramer's rule.

## A partial matrix of order seven with no extension

The following four rows $V$ have $VV^*=7I$. Take $P=V^*$.

```
3333000
0024300
0204030
0442441
```

In fact no nonzero vector $w\in(\{0\}\cup\mu_6)^7$ satisfies
$Vw=0$. Modulo $1-\omega$ the columns of $V$ are four copies of
the first column of $J_4-2I_4$ followed by the other three.
This sign matrix is invertible modulo three. Thus the last three
entries of $w$ must vanish. The determinant of the first four
columns of $V$ is $3+12z$, so $w=0$.

## Seven and three completions

For seven take the all-ones column of length four. Its remaining
Gram matrix is $4I-J$. The reduction modulo two has rank one
and all entries have norm one or nine.

For three use a full matrix of order six, with rows indexed by
$s\in\{1,-1\}$ and $j=0,1,2$. Take the six characters $s^a\omega^{bj}$
with $a=0,1$, $b=0,1,2$. Delete the characters $1,s,\omega^j$.
This exhibits a pair agreeing up to signs, and the inner product
within one sign class at distinct $j$ has norm three. The second
table gives three choices.

## All four component counts when the ternary Gram vanishes

Set $W_\infty=\tau I_3$ and use the three matrices

$$
(W_a)_{ij}=\omega^{ij+aj^2},\qquad i,j,a\in\{0,1,2\}.
$$

These are the four bases of Section 2, since the three entries
of a row of $W_a$ have product $\omega^{2a}$. We display pairs
$P,W$ with $PP^*+WW^*=nI$, where $W$ is a vertical stack of bases.
This identity alone verifies the orthogonality of $P$. It follows
for each array by multiplying its rows with
$z^2=z-1$, $\bar z=1-z$. More explicitly the diagonal blocks of
$PP^*$ have size three and equal $(n-3)I$. For blocks $a,b$ in
different positions the entries are
$-\sum_j(W_a)_{ij}\overline{(W_b)_{kj}}$ on row $i$, column $k$.

For $c=1$, $n=6$, take $P$ to be two stacked copies of $W_0$
and $W$ the stack of $W_\infty,-W_\infty$. The cross block is
$3I$. This gives 12 completions.

For $c=2$, $n=6$, take $W$ to stack $W_\infty,W_0$ and use

```
000
024
204
220
202
022
```

For $c=3$, $n=9$, take $W$ to stack $W_\infty,W_0,W_1$ and use

```
000000
002244
004422
120325
144121
302125
420202
022042
202402
```

For $c=4$, $n=12$, take $W$ to stack $W_\infty,W_0,W_1,W_2$ and use

```
000000000
000222444
002044224
013303141
033141103
035123521
252401522
210041342
252023300
511315313
315331115
331115135
```

The counts for these last three arrays are two, one and zero.
In particular the last partial matrix has identically zero
ternary Gram difference, just like the first one. The four
occupied bases obstruct completion. By the two-column theorem
even a single additional column would imply completion.

## Repeating a defect at larger orders

Each count occurs at infinitely many orders. Let $P$ be one of the
examples of order $n$ above, let $H$ be any full $BH(n,6)$, and
let $h_1,\ldots,h_t$ be the columns of a $BH(t,6)$ with
$h_1=\mathbf1$. Use the columns

$$
h_1\otimes P,\quad h_2\otimes H,\quad\ldots,\quad h_t\otimes H .
$$

An additional column must be constant in its first coordinate,
since the last $t-1$ families span $h_1^\perp\otimes\mathbb C^n$.
Removing the repetition gives a bijection of completions.
One may take $t$ to be any power of two. Full matrices at the
orders used above come from the displayed order seven or from
tensor products of Fourier matrices of orders two and three.
