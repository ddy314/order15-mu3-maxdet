# A matched construction of 80 rows at order 134

We use the [two-matrix criterion](modes.md) with $u=11$, $m=22$,
$k=6$. The 22 triples pass the [perfect matching test](pairs.md).
All **22 labels** can individually
be realized with the same 68 initial rows. Each gives **three**
orthogonal additions. We realize four labels simultaneously, giving
**80 mutually orthogonal rows**. The full set of labels in the
table does not give a full matrix.

## 1. One short word of monomial blocks

Write $z=e^{\pi i/3}$. A digit triple $0ab$ denotes the diagonal
matrix with diagonal $z^a,z^b$. For $1ab$ interchange its columns.
Use the following eleven blocks $D_j$ in order, indexed from zero.

~~~
005 140 001 140 021 114 154 014 030 105 103
~~~

Take $V_{ij}=D_{j-i}$ in block indices modulo eleven.
Then $VV^*=11I$. To check the five nontrivial sums
$\sum_j D_jD_{j+l}^*$ up to adjoints, here are the exponents of
the nonzero summands in each entry. Every string sums to zero
when its digits are read as powers of $z$.

| $l$ | upper left | upper right | lower left | lower right |
|---|---|---|---|---|
| 1 | 240 | 03034141 | 10340303 | 042 |
| 2 | 00432 | 435201 | 231405 | 40023 |
| 3 | 51532 | 032145 | 140143 | 23515 |
| 4 | 4351512 | 2035 | 2525 | 4215153 |
| 5 | 55132 | 243015 | 431401 | 23155 |

Take $W_+$ to be the first six rows of $V$. For $W_-$ take the
same rows, reading their columns in this order.

$$
1,0,\ 10,11,\ 16,17,\ 15,14,\ 18,19,\ 2,3,\
13,12,\ 20,21,\ 4,5,\ 8,9,\ 7,6.
$$

This preserves monomial blocks. These data specify the 68 rows
by Section 1 of the criterion, with the cubic character at
$q=16$ as in [the first example](pairs.md).

## 2. Column data

Use $N_t=P Z_t$. The table gives the **columns** of $Z_+,Z_-$.
A dot means zero. A digit $a$ is $z^a$, so a digit 0 is one.

~~~
h  Z+                     Z-
00 .....0.2....5..2....1. ..4......35.....0..4..
01 ..5.0....44........3.. ......2......51..0..2.
02 .5...41...4.......1... ........5....0.1.0..0.
03 .0....3.3.....2..1.... .....5.....2.4....5.5.
04 .4.1...20......2...... ..........1.0...3.0..4
05 ......0..05..2.......4 .3.2...........0.54...
06 ........0..5.5...5..4. .0.34.........1...1...
07 4.3.........1.....3.3. .....5...0.5..5.1.....
08 ..0..1.......22...5... 0......4..3......5..4.
09 3...4...........3..14. ...3...0...2.31.......
10 .........4.....02.3..2 .52.5..1....0.........
11 3..4.........1.....1.5 .....3.1.4....3.5.....
12 ...52....3.4....3..... 1.....5.......1...3..1
13 .1....1.3......5....1. ...43......5....2..3..
14 5..51..44............. ...........2.5..4.5.5.
15 .1...14..21........... ..4.........1....2.5.5
16 .03.......4....2.....3 ....5.5..0..0......5..
17 ......1.4..3.3......2. .1.0.1.........4..2...
18 ..4..5..1....00....... 1.....5....4....0...5.
19 3....0.2.3.5.......... ..2.........5..1.0...3
20 ..3..2.......3.2...5.. 5......32.2......4....
21 .........54....13.4... 2..0.00.....5.........
~~~

Each column has five entries in distinct coordinate pairs.
Its two signs occupy complementary sets of pairs outside the
pair of $h$. This gives (1) and the diagonal of (3). Equation (2)
reduces to $W_t Z_t=W_t$. For a direct check of a column $x$
of $Z_+$, split it into two-entry parts $x_j$. For $i=0,1,2$ sum

$$
\sum_{j=0}^{10} D_{j-i} x_j
 = D_{\lfloor h/2\rfloor-i} e_{h\bmod2}.
$$

For $Z_-$ use the indicated column permutation on $W_+$ in the
same multiplication. Each side uses only the displayed blocks.
For instance column 0 of $Z_+$ gives

$$
D_{2-i}e_1+z^2D_{3-i}e_1+z^5D_{6-i}e_0+
z^2D_{7-i}e_1+zD_{10-i}e_0=D_{-i}e_0.
$$

These column identities verify the individual realizations.

## 3. The simultaneous choice

Use $J=(0,1,12,13)$ and write

$$
G=\begin{pmatrix}3I_2&zI_2\\\bar z I_2&3I_2\end{pmatrix}.
$$

For both signs the indicated columns give

$$
\begin{aligned}
E_J^* W_t^* W_t E_J &=G,\\
E_J^* Z_t^* Z_t E_J &=5I_4,\\
E_J^*(Z_t+Z_t^*) E_J &=G-3I_4.
\end{aligned}
$$

For the last identity the only nonzeros of the four-by-four
restriction of $Z_+$ are $\bar z$ at labels $(12,0)$ and $z$
at $(1,13)$. For $Z_-$ they are $z$ at $(0,12)$ and $\bar z$
at $(13,1)$.

Since $Q_t=P(3Z_t-2I)$ before restriction, its restricted column
Gram is

$$
2(45I_4-6(G-3I_4)+4I_4)=134I_4-12G.
$$

This verifies the remaining condition for the four labels. For
example, the printed columns at labels 0 and 2 cannot be included
together. Their entry in the left side of (3) for the positive
sign is $-30z$.
