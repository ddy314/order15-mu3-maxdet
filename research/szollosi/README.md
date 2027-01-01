# Szőllősi's sixth-root conjecture through two circulants

[Problem 9 of Egan et al., §5.3](https://arxiv.org/pdf/2610.27175v3#page=12)
asks for a matrix of sixth roots $H$ with $HH^*=2pI$ for every prime $p$.
This is the zero off-diagonal Gram energy case over the same Eisenstein
integer ring used in the order-15 problem, with the alphabet enlarged by signs.

**Pilot result.** For two circulants with each word constant on multiplicative
cosets of index at most six, the primes that work are exactly

$$2,3,5,7,11,13,17,19,29,31,61.$$

The two indices can differ. This restricted computation makes no claim of
priority. It leaves the unrestricted conjecture open.

## How to reproduce

Run from the repository root with Python 3 and the standard library.

```sh
python research/szollosi/search.py
```

The columns count words passing a row-sum filter, distinct autocorrelation
vectors for these words and ordered pairs, followed by a witness when one
exists. Digits are exponents of $z=\exp(\pi i/3)$ in increasing powers of the
least positive primitive root modulo $p$. The script checks all shifts directly
for one witness at every successful prime. Counts include symmetries and
do not count equivalence classes.

## Why only finitely many primes need checking

Use the [two-circulant construction of Czifra, Matolcsi and Szöllősi,
equations (14)–(15)](https://arxiv.org/pdf/2511.11230#page=9).
For circulants $X,Y$ with first rows $x,y$, the block matrix

$$H=\begin{pmatrix}X&Y\\Y^*&-X^*\end{pmatrix}$$

works exactly when $C_x(t)+C_y(t)=0$ at every nonzero shift, where
$C_x(t)=\sum_j \overline{x_j}x_{j+t}$ with indices modulo $p$.
The off-block terms cancel because circulants commute. Summing over shifts
gives $|\sum x_j|^2+|\sum y_j|^2=2p$.

Normalize each word at zero to 1 by an independent phase. For a word of
index $k\mid p-1$, set $d=(p-1)/k$. Its sum is $1+du$, where $u$ is the
sum of the $k$ coset values. A nonzero Eisenstein integer has modulus at
least 1. At least one side has $u\ne0$ since $2p>2$. For that side,

$$(d-1)^2\le |1+du|^2\le 2p=2+2dk.$$

Hence $d(d-2k-2)\le1$ and $d\le 2k+2$ for integral $d,k\ge1$.
For $k\le6$ this gives $p\le85$.

For each remaining prime the script enumerates all allowed exponent
strings, keeping only minimal periods to avoid duplicate words. It drops
a word of squared row sum $N$ if no word has squared row sum $2p-N$.
Multiplying the shift by a subgroup element leaves the autocorrelation
unchanged by a change of summation variable. Thus $k$ shifts suffice per
word. Expanding them into a common order permits exact matching across
different indices. Coordinates in the basis $1,z$ use $z^2=z-1$ throughout.

## What to try next

The [survey's Appendix C](https://arxiv.org/pdf/2610.27175v3#page=22)
records orders 86 and 94 and points to 106. A later
[preprint by Schumer, Table 1 and §8](https://hexagonmath.org/pdf/2612.04056v1)
reports 106 and 118 and points to 134. As a positive control the script
reconstructs the first order-106 example from Table 1 and verifies every
periodic correlation. The second word uses conjugation on alternating
blocks of 13 digits. This example lies outside the search above.

| Order | Eligible words | Distinct vectors | Ordered pairs |
|---:|---:|---:|---:|
| 106 | 0 | 0 | 0 |
| 122 | 4,504 | 2,262 | 48 |
| 134 | 5,400 | 2,712 | 0 |

At $p=67$ the row-sum filter alone leaves plenty of candidates. None has
the required opposite vector. The next available index is 11, giving
$6^{11}$ raw words per side. A useful next test is to group them by
row sum before computing correlations and compare the cost with the
eight-row border in Schumer's Theorem 5.1. Neither larger search is run here.
