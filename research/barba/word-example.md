# A full type of sixteen words and a maximum of 97 blocks

Here is explicit input for the [ten-bit theorem](words.md).
We construct 81 blocks and a whole type of 16 further blocks.
For these 81 the exact maximum is 97. The example illustrates
two independent steps. An intertwining identity enforces the
congruence modulo five. Binary orthogonality then enforces all
the remaining sign conditions at once for sixteen words.

## 1. The matching and the signs

Use the order-80 matrix $D_0$ made from table (4) in
[the four-word construction](corner-examples.md), in the order
displayed there. With $E,F$ from the ten-bit theorem write

$$
D_0=4(E H E^T+F W_0 F^T).
$$

There are no cross terms, since every four by four cell block
is a signed outer product of a character with itself.
The character $h_0$ gives $H$. The other three characters give
three matrices of order 20 in $W_0$, with no mixing between
characters. This proves the cell support condition. The Gram
identities for $H,W_0$ follow from those for $D_0$. The row
and column sums of the blocks of $H$ are $2[a=b]$ by the two
constant cells in each word.

For clarity, on character $r=1,2,3$ put
$(p_r,q_r)=(2,1),(3,3),(4,4)$ respectively. With
$T_c f(d)=f(d+c)$ and $R f(d)=f(-d)$ on $\mathbb Z/5$, the
matrix of $W_0$ on this character is

$$
\begin{pmatrix}
 T_p&T_pR&T_pR&T_qR\\
 -T_pR&T_p&-T_{-q}R&T_{-p}R\\
 -T_pR&T_{-q}R&T_p&-T_{-p}R\\
 -T_qR&-T_{-p}R&T_{-p}R&T_p
\end{pmatrix},\qquad (p,q)=(p_r,q_r).
$$

So each group block of $W_0$ is a signed permutation on 15
indices. Define a skew signed permutation $J_0$ preserving
each character. A tuple $(a,b,c,\epsilon)$ means the block
from row group $a$ to column group $b$ is $\epsilon T_c$.
Fill the reverse block by negative transpose.

| $r$ | First block | Second block |
|---:|---|---|
| 1 | $(0,1,3,+)$ | $(2,3,1,+)$ |
| 2 | $(0,2,1,+)$ | $(1,3,0,-)$ |
| 3 | $(0,3,3,+)$ | $(1,2,0,+)$ |

Then $W_0 J_0=J_0 W_0$. This can be checked one character
at a time with $R T_c=T_{-c}R$ and $T_cT_b=T_{c+b}$.
For example at $r=1$ the $(0,0)$ blocks are
$-T_2R T_{-3}=-R$ and $-T_3T_2R=-R$.
Every cell meets each of the other groups once in this matching.

In each group order the 15 indices by $i=3d+r-1$, starting
at zero. Let $\pi_b$ be the permutation giving the column index
of the one in row $i$ of $(W_0)_{0b}$. Set

$$
A_0=\{0,1,4,5,6\},\qquad A_1=A_2=A_3=\{1,3,4,5,6,9\}.
$$

Use diagonal signs $S_{b,\pi_b(i)}=2[i\in A_b]-1$,
where the subscripts specify the position on the diagonal.
In the ten-bit theorem take

$$
W=W_0 S,\qquad J_1=S J_0 S,\qquad J_2=J_0 .
$$

This preserves all the support and Gram identities and gives
$WJ_1=J_2W$. Use (2) of that theorem to form $C,D$.
In particular the new $D^T$ uses the switched $W$.

## 2. Labels and words

An integer from 1 to 15 denotes its four binary digits, with
addition of labels given by exclusive or. In the columns below
give the five consecutive triples of a label list.

| List | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| $L_0$ | 1 2 3 | 4 8 12 | 7 14 9 | 6 11 13 | 10 5 15 |
| $L_1=L_2$ | 1 2 3 | 4 8 12 | 11 5 14 | 10 13 7 | 9 6 15 |
| $L_3$ | 1 2 3 | 4 8 12 | 7 14 9 | 6 13 11 | 10 15 5 |
| $U$ | 1 2 3 | 4 8 12 | 7 9 14 | 5 15 10 | 13 6 11 |

Use the first three lists for the respective groups of $\Lambda$.
Every list partitions the nonzero vectors into triples summing to
zero. For each $x\in\mathbb F_2^4$ define a type-zero word by
taking the two bits at position $d$ to be the dot products of $x$
with the first two entries of triple $d$ of $U$. Its 15 character
values are $(-1)^{x\cdot U_i}$, using $r=1,2$ as the coordinate
characters. Two distinct words agree in exactly one letter.
Indeed the seven nonzero labels perpendicular to their difference
in parameters meet every triple in one or three labels, forcing
one triple with three labels.

To check the signs put $V_{bi}=L_{b,\pi_b(i)}$. Here are the
permuted lists for checking the three short binary products below.

| $b$ | $V_b$ in five groups of three |
|---|---|
| 0 | 7 11 15 / 6 5 3 / 10 2 12 / 1 8 9 / 4 14 13 |
| 1, 2 | 10 5 12 / 11 8 3 / 4 2 15 / 1 6 7 / 9 13 14 |
| 3 | 10 14 12 / 6 8 3 / 7 2 5 / 4 15 11 / 1 13 9 |

Reading labels as binary columns, addition gives

$$
\sum_{i\in A_b}U_i=\sum_{i\in A_b}V_{bi}=0,\qquad
\sum_{i=0}^{14}U_i V_{bi}^T=0_{4\times4}
\quad\text{over }\mathbb F_2. \tag{1}
$$

The negative nonzero labels in the Walsh test have indices
in the symmetric difference of $A_b$ with
$\{i:x\cdot U_i=1\}$. Their label sum vanishes by (1).
The latter set has size zero or eight and meets $A_b$ evenly
by (1). Thus the weight including the sign at label zero is
$|A_b|+[b=0]=6$ modulo four. The Walsh test holds for all 16
words. This proves the claimed 97 blocks by the construction
formulas in the ten-bit theorem.

## 3. Why the other three types cannot start

For any input to that theorem, a necessary condition for a
single word of type $a$ is that the product of the 15 nonzero
entries of $W_{ab}$ equal $-(1-2[a=b])$ for every $b$.
Indeed the character values of a word have product one on
each triple, and the Walsh test requires an even number of
negative signs including the sign at zero.

For our $W$ the products are

$$
\begin{pmatrix}
1&-1&-1&-1\\
-1&-1&1&-1\\
-1&-1&-1&1\\
-1&1&-1&-1
\end{pmatrix}.
$$

They follow directly from the signs of the displayed shifts
and the diagonal switch. On the last three diagonal blocks the
required product is positive. Thus only type zero occurs. Its
upper bound is 16 by projection to two letters, proving the
maximum. This example shows how the short binary products can
supply a complete type. A full solution within this prescription
would need the other types as well. The [complete design at
145](even.md) uses a different prescription.
