# Splitting the quotient into seven binary layers

For the [explicit quotient](planes.md) we construct a binary
square $A$ of order 511 with the following properties on **both**
the row and the column sides.

1. The 49 blocks of order 73 have the prescribed line sums of
   [profile I](seven.md). The full line sums are 247.
2. Each cell of order seven on a pair of fibers has line sum
   $T_{xy}$. The Gram on vectors constant on the fibers is the
   required one.
3. Within every fiber the seven rows meet pairwise in 119
   positions. The same holds for columns.

For rows in distinct fibers the sum of the seven intersections
over relative shifts is therefore correct, but the individual
intersections remain to be prescribed. The construction below
solves a projection of the problem. The [isometry criterion](seven.md)
allows arbitrary sets of the indicated sizes for a full lift.

## 1. A splitting rule

View $T$ as the edge labels of a bipartite graph with one vertex
per row and one per column. On each edge of label $t$ choose a
$t$-set $S$ in $\mathbb Z/7$, then put
$A_{i,x;j,y}=[\,j-i\in S_{xy}\,]$. At **each** vertex the
frequency of zero and of each element of $E=\{3,5,6\}$ is to be
31, and that of each element of $D=\{1,2,4\}$ is to be 41.

Let $f_t$ be the number of incident edges of label $t$. Set

$$
r=31-f_5-f_6-f_7,\qquad
s=(31-f_1-f_4-f_7)/3,\qquad d=(f_2+f_5)/3 .
$$

For $L_j=2^j\bmod7$ use subscripts modulo three, and put
$U_j=\{0,L_j\}$, $V_j=D\setminus\{L_{j-1}\}$. Both pairs have
difference $\pm L_j$. Make the following choices.

* Use the empty set, $\{0\}$ and their complements for
  $t=0,1,7,6$ respectively.
* For $t=3$ choose $D$ or $E$. For $t=4$ adjoin zero to that
  choice. Use $E$ on exactly $r$ of the combined edges at
  each vertex.
* Give the edges of labels 2 and 5 an index $j$, using each
  index $d$ times at each vertex. Choose a sign on them by
  the following table. Complements are in $\mathbb Z/7$.

| Label | Positive | Negative |
|---|---|---|
| 2 | $U_j$ | $V_j$ |
| 5 | $V_j^c$ | $U_j^c$ |

At a vertex let $c_j$ be the number of 2-edges of index $j$.
The prescribed positive degrees for each index are

$$
p_j=s+c_{j+1}-c_{j+2}. \tag{1}
$$

**Why this works.** Each member of $E$ occurs $r+f_5+f_6+f_7$
times. A set on a 2- or 5-edge contains zero exactly when
positive. Since $\sum p_j=3s$, zero also occurs 31 times.

For $L_j$, among the 2- and 5-edges the negative choices all
contain two members of $D$ and the positive ones contain one.
Start with a count of all $3d-3s$ negative edges. Correct for
the missing and added occurrences of $L_j$. The negative
2-edges of index $j+1$ and negative 5-edges of index $j$ miss it.
The positive 2-edges of index $j$ and positive 5-edges of index
$j+1$ add it. This gives

$$
3d-3s-c_{j+1}-(d-c_j)+p_j+p_{j+1}=2d-s.
$$

Thus the three counts on $D$ agree, and the total 247 makes
each 41.

For any nonzero shift $h$, the intersection $|S\cap(S+h)|$
for $D$ or $E$ is one. Complementing a $t$-set adds $7-2t$
to its intersection. The only shift dependence thus comes
from the pairs $U_j,V_j$ or their complements, through
$[\,h=\pm L_j\,]$. Equal degrees $d$ make the total independent
of $h\ne0$. Its sum over these six shifts is
$\sum t(t-1)f_t=961-247=714$ at every vertex. This proves
the intersection 119 on both sides.

## 2. Making the choices simultaneously

We give small tables for the graph from [the eight planes](planes.md).
Use the order $\star,1,\ldots,8$ for the nine classes. Within a class
all vertex counts agree. The following values follow by tallying
the five digits with multiplicities $1,2,2,2,2$ and including
the border.

~~~
           *  1  2  3  4  5  6  7  8
rows    r 13 13 15 17 18 12 21 16 17
        s  1  3  4  2  2  6  1  2  2
        d  9  8 12  9  7 10  6  9  8
columns r 13 11 16 15 16 19 16 17 19
        s  1  4  3  2  2  4  3  2  2
        d  9 12  8 10  8  7  9  8  7
~~~

We will assign fractions to edges in a bipartite graph with
prescribed integral degrees. A fractional assignment between
zero and one can always be made integral. At any vertex incident
with a strictly fractional edge there must be at least two.
On an even cycle of such edges add and subtract alternately
until one more edge is integral. Iterate. This preserves all
degrees and terminates.

### The choice on labels 3 and 4

Use the following totals for the choice $E$ across each pair
of classes, spreading the indicated number uniformly on all
3- and 4-edges there. Use zero if there are no such edges.

~~~
 1  0  0  3  0  0  0  0  9
 0 27  0  0  0  0  0 36 54
 0 27  0  0  0 63 36  0  9
 9  5  0  0  0  0 58 27 54
 0  0  0  0 18 27 27 72 18
 0  0  9  0 36 36 23  0  4
 3  0 63 42 54 18  0  0  9
 0  4 54 36  9  9  0 18 14
 0 36 18 54 27 18  0  0  0
~~~

Each entry is at most the available number. For two planes this
number is nine times the weighted count of digits 3 and 4 in
their word. On the border one just counts the indicated edges.
The row and column sums are $r$ times the respective class
sizes. Since each of these subgraphs has constant degrees
on each side, the fractional degrees are exactly $r$. Apply
cycle rounding.

### Indices and signs on labels 2 and 5

In the following table read one character for each offset
$h=y-x$ with label 2 or 5 in the corresponding pair of planes,
in increasing order of $3h_1+h_2$ with coordinates in $0,1,2$.
At the border use just one character for a whole class when
its label is 2 or 5. A dot denotes no characters.

~~~
. 4 . . . 5 0 . .
. 205 b08b1 9864 048 73 84 30a4 7
4 00b840 08441 08 b08 . b7b3b 782887 04444343
. 730848 704b 0088 484800 40 . 48b4 3
. 5804 4 a40090 30 76 88483b . .
. b720b 3b70 bb43b 07737 443 7883 8418 .
. 1404 . 88 4 827b4 0 . 08084
4 4332 0b4 4480 . 78 888008 04814 87
1 b84 94 808 0040 ba27 40 4 4807
~~~

Interpret a character as $4k+e$ with digits $0,\ldots,9,a,b$
for $0,\ldots,11$. Assign index $k+x_1$ to its edge at source
$x$ and give it positive fraction $e/3$. At the border use
the first coordinate of the unique plane point in place of $x_1$.

Here are details to verify the table without developing the square.
At a plane vertex use relative indices, subtracting the first
coordinate of the vertex. Thus count a character at index $k$
in its row and $k-h_1$ in its column, using $k$ at a plane
endpoint of a border edge. At each index count all characters,
count those of label 2, and sum the remainders $e$. These three
counts are $d,c_j,3(s+c_{j+1}-c_{j+2})$, respectively. For
example, in the first plane row the eight plane words have
$3+5+4+3+2+2+4+1=24$ characters. Each of the three indices
occurs eight times with $c_j=2$ and remainder sum nine. In
the first plane column the vectors $(c_j)$ and $(p_j)$ are
$(6,5,5)$ and $(4,3,5)$. At a star vertex each character supplies
three edges of each index, with positive degree $e$ per index.
There are three characters there and their remainders sum to
one on either side.

The positive degrees are therefore (1), with the same cyclic
shift of indices on both sides of that identity at each vertex.
Apply cycle rounding separately in the three graphs of fixed
index. This finishes the binary construction.

## 3. The remaining equation

The seven layers give $Z$ as in [the criterion](seven.md).
We have $Z\mathbf1=Z^T\mathbf1=10\rho\mathbf1$ and the
diagonals of $ZZ^*$ and $Z^*Z$ are 128. The Gram at the
constant character is already exact. What is still needed
is $(ZZ^*)_{xy}=1$ for $x\ne y$. In particular, the
projections above do not certify an Ehlich matrix.
