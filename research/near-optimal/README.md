# How many sign changes can repair a Hadamard minor?

[Problem 7](https://arxiv.org/pdf/2610.27175v3#page=11) asks whether the
real maximum determinant approaches the Ehlich bound throughout orders
$3\bmod 4$ and the Ehlich–Wojtas bound throughout orders $2\bmod 4$.
Section 5.2 discusses near-optimal families in the second class.
[Appendix C](https://arxiv.org/pdf/2610.27175v3#page=22) also reports
Kawakami's preliminary construction in the first class for
$n=28q^2+3$ with $q$ a power of two at least 16. The all-orders
quantifiers matter in both questions.

Here we test one possible construction. Start at a real Hadamard order
$N$, delete $d=1$ or $2$ rows and the same number of columns, and flip
$s$ entries of the remaining $n=N-d$ square. Write $B$ for this sign
matrix and $R=|\det B|/n^{n/2}$.

**Obstruction.** Uniformly over the choices of deletions and flips,

$$
s=o\left(\frac{N\log N}{\log\log N}\right)
\quad\Longrightarrow\quad R\longrightarrow0.
$$

In particular, even keeping $R$ bounded away from zero requires
$s=\Omega(N\log N/\log\log N)$. This rules out a linear budget for this
method. It gives no upper bound on other constructions.

## A polynomial estimate

Let $H$ be the starting Hadamard matrix divided by $\sqrt N$, so
$H^TH=I$. Put $E_{ij}=-2H_{ij}$ on the flipped entries and zero
elsewhere, $A(z)=H+zE$, and let $F(z)$ be its retained minor determinant.
Thus $F$ is a polynomial and $F(1)=N^{-n/2}\det B$. Set $c=s/N$ and
$M(t)=\max_{|z|=t}|F(z)|$.

**Outer circle.** If a row has $b$ flips, its squared norm at $|z|=t$
is at most $1+4b(t+t^2)/N$, also after dropping columns. Hadamard's
inequality and $1+x\le e^x$ therefore give

$$
\max\bigl(|\det A(z)|,|F(z)|\bigr)\le e^{2c(t+t^2)}.
$$

In particular $M(2)\le e^{12c}$.

**Inner circle.** Choose $r=1/(4(1+c))$. Each absolute row sum of
$H^TE$ is at most $2s/N$, by summing the contributions of individual
flipped entries. Thus $\|zH^TE\|_\infty\le 2cr\le1/2$ for $|z|=r$,
using the induced infinity norm. The Neumann series bounds the absolute
row sums of $(I+zH^TE)^{-1}$ by two. Multiplying on the right by $H^T$
shows that each entry of $A(z)^{-1}$ has modulus at most $2/\sqrt N$.
Jacobi's complementary minor identity expresses $|F(z)|$ as $|\det A(z)|$
times the absolute determinant of the complementary $d$-square of its
inverse, with row and column roles exchanged. Consequently

$$
M(r)\le e^{2c(r+r^2)}
\left(\frac{2\sqrt d}{\sqrt N}\right)^d .
$$

**Interpolation.** For $F$ not identically zero, Hadamard's three-circles
theorem gives $M(1)\le M(r)^\theta M(2)^{1-\theta}$ where
$\theta=\log 2/\log(8(1+c))$. Since $(N/n)^{n/2}\le e^{d/2}$,

$$
R\le e^{d/2+12c}\left(\frac{2\sqrt d}{\sqrt N}\right)^{d\theta}.
$$

The inequality holds trivially if $F$ vanishes identically. When
$c\le\log N$, the negative term $-d\theta\log N/2$ in the logarithm
has magnitude at least a constant times $\log N/\log\log N$ for large
$N$. This proves the obstruction. Applying it to subsequences gives
the stated necessary lower bound on $s$.

## Relating the estimate to Problem 7

The two targets have positive limits after Hadamard normalization.
For $W_n=(2n-2)(n-2)^{(n-2)/2}$ the limit is $2/e$. For $E_n$,
take the exact balanced seven-block bound with $m_j=n/7+O(1)$ in the
[Ehlich determinant formula and Theorem 25](https://arxiv.org/pdf/2104.06756#page=20).
Writing $a=n-3$ gives

$$
\frac{E_n^2}{n^n}
=\left(\frac an\right)^{n-7}
\prod_{j=1}^7\frac{a+4m_j}{n}
\left(1-\sum_{j=1}^7\frac{m_j}{a+4m_j}\right)
\longrightarrow e^{-3}\left(\frac{11}{7}\right)^7\frac4{11}.
$$

The looser explicit upper bound in Theorem 25 has the same limit after
normalization. Hence a repair below this edit threshold also has vanishing
ratio to its corresponding Problem 7 target. A next question is whether the necessary edit budget
can be increased, or whether some superlinear repair yields a positive
limiting lower bound.

## Small exact experiment

Run `python research/near-optimal/minor_repair.py` with standard Python 3.
The script uses the unscaled Sylvester matrix of order eight, deletes
the first $d$ rows, and exhausts flip sets of each size from zero to
three. Each cell gives the largest absolute determinant and the number
of flip sets attaining it. Column indices start at zero.

| Deleted columns | 0 flips | 1 flip | 2 flips | 3 flips |
|---|---:|---:|---:|---:|
| 0 | 512 (1) | 512 (21) | 512 (126) | 576 (56) |
| 0, 1 | 128 (1) | 128 (12) | 160 (12) | 128 (264) |
| 0, 2 | 0 (1) | 64 (16) | 128 (16) | 160 (16) |

The zero-flip column is cross-checked by Jacobi's identity on the
deleted square. Even the singular minor reaches $W_6=160$ with three
flips. Small-order successes like this do not persist at linear edit
cost as the dimension grows.
