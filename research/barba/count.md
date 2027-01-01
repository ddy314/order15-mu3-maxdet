# Counting inequivalent optimal matrices at order 145

We give a family containing exactly

$$
\boxed{\frac{18!}{378}(30^9+6\cdot 2^9)
=333\,380\,745\,157\,439\,989\,481\,472\,000}
\tag{1}
$$

equivalence classes of real sign matrices of order 145 attaining
$17\cdot12^{144}$. We allow permutations and sign changes of rows
and columns, and also transposition. This counts the family below,
without an assertion that it exhausts all optimal matrices.

The corresponding symmetric $(145,64,28)$ designs have trivial
automorphism group except for

$$
\frac{18!}{54}\cdot2^9
=60\,703\,987\,728\,384\,000
$$

classes with automorphism group cyclic of order seven.

## 1. The choices

Use the [even prime power construction](even.md) with $q=8$.
Keep the norm form and the coordinates of the affine plane fixed.
Make two independent choices.

1. On the seven nonzero points of each direction choose a Fano
   plane, using its seven lines as the rows of $D_i$ on those
   columns. Row order inside $D_i$ is immaterial.
2. Assign the 18 distinct rows of the matrix $W$ below bijectively
   to the nine upper and nine lower groups. Assign the corresponding
   rows of $V$ in the same way.

There are $7!/|\operatorname{GL}(3,2)|=30$ choices of the first
kind in each direction. Indeed on the nonzero vectors of
$\mathbb F_2^3$ the third point on the line through $x,y$ is
$x+y$, so the permutations preserving this line system are
exactly the invertible linear maps. Their number is $7\cdot6\cdot4$.

## 2. A border with distinguishable rows

Here is $W$, split after its tenth column. Complement the first
ten columns to obtain $V$ and put $x=(0_{10},1_9)$ above $V$.
The resulting binary square has all row sums nine and all
distinct row intersections four, as is checked by the strings.
Thus it gives the required normalized Hadamard core. Equivalently
use the order-20 array of [Section 4](even.md), normalize its
first row and column, and select the **third** row of the full
array for $x$, keeping the original order inside each part.

~~~text
0010010111 001011001
1001100110 010001011
0101001011 010111000
1100011100 001101010
0110111000 110001001
1100001110 100010101
0011001101 100100011
0101100101 101001100
0001111010 101010010
0100110011 000100111
1001011001 011000101
1110000011 111000010
0010101110 011100100
1000110101 110110000
1011010010 100101100
1010101001 000011110
1111100000 001110001
0111010100 010010110
~~~

The [recognition theorem](recognition.md) identifies the border
columns. Their weights on the border rows are 1 and 8 in the two
parts. The matrix $W$ is read off by restricting one row of
each interior group to these columns.

We verify that even an arbitrary permutation of columns within
the parts cannot permute the rows of $W$ nontrivially. Let
$g_{ij}$ count common ones in the **first ten** positions of
rows $i,j$. Start with all labels $a_i=0$. Replace each label
simultaneously by the rank, starting at zero among distinct
values in increasing lexicographic order, of

$$
\left(a_i,\ \operatorname{sort}\big((a_j,g_{ij}):1\le j\le18\big)\right).
$$

Include $j=i$. Every permutation preserving these intersection
numbers preserves the successive labels. Here are the five
successive lists in the printed row order.

~~~text
 0  0  0  1  0  1  0  0  0  0  0  0  0  0  0  0  0  0
 1  0  0  2  0  2  1  1  1  1  0  0  0  0  1  1  1  0
 3  0  0  4  0  4  3  3  2  3  0  1  0  0  3  2  3  1
 8  2  0 12  1 12 11 10  7 11  3  5  3  2  9  6  9  4
10  3  0 16  1 17 14 13  9 15  5  7  4  2 11  8 12  6
~~~

All final labels are different. The columns within each part
are distinct, so they too are fixed once the rows are fixed.
The border rows are then determined by $U$.

## 3. Isomorphisms and the count

By [recognition](recognition.md), an isomorphism induces on the
63 pairs a map in the group

$$
G=\{x\mapsto a x^{2^j}:a\in\mathbb F_{64}^{\,*},\ 0\le j<6\},
\qquad |G|=378 .
$$

It must transport the nine Fano planes and the assignments of
$W$, since the latter rows are intrinsically distinguished.
Conversely any such map transporting the data gives an isomorphism.
Indeed it preserves $C$, carries the two copies of the directions
in the same way, and carries the rows of each $D_i$ onto the
lines of the target plane. These permutations preserve the
formulas for the interior and border. They also determine the
isomorphism uniquely, since the upper rows are distinguished
by their lines and the lower rows by the corresponding columns
of $C$.

The kernel on directions is exactly the seven scalar maps with
$a\in\mathbb F_8^{\,*}$ and $j=0$. In fact any map fixing the
directions sends independent $x,y$ to $b x,c y$ respectively,
and additivity on $x+y$ forces $b=c$. All nonzero vectors
therefore have the same scalar. The induced group of order 54
acts freely on the $18!$ bijections assigning border rows. Fix
one assignment from each orbit. The remaining action on the
nine Fano planes is the simultaneous scalar group of order seven.

A specified seven-cycle preserves exactly two of the 30 systems.
To see this, an order-seven element of $\operatorname{GL}(3,2)$
has an irreducible cubic as its characteristic polynomial.
Indeed the nontrivial seventh roots over $\mathbb F_2$ have
degree three. There are two such cubics from the six roots.
Each gives one conjugacy class with centralizer the seven
nonzero field multiplications, by viewing the space as
$\mathbb F_8$. Hence each system has $2\cdot168/7=48$
seven-cycles in its automorphism group. Double counting over
the $6!$ cycles gives $30\cdot48/6!=2$.

The scalar action thus fixes $2^9$ choices of the nine planes
and has orbits of length seven on the others. The count of
nonisomorphic designs is

$$
\frac{18!}{54}\left(2^9+\frac{30^9-2^9}{7}\right),
$$

which gives (1) and the asserted automorphism groups.

## 4. Passing to optimal sign matrices

For $X=J-2A$ both Grams are $144I+J$. If signed row and column
permutations carry one such matrix to another, the row Gram
forces all row signs to agree and the column Gram does the
same for column signs. The line sums are 17, so the two signs
cancel. The same argument applies after transposition. But
the row and column quadruples in the [recognition theorem](recognition.md)
exclude a transposition between members of this family. Thus
the count is unchanged even with all these equivalences.
