# A positive fraction of prescribed deletions and nearly linear random deletions

Let $H\in BH(n,3)$ mean that its entries are in
$\mu_3=\{1,\omega,\omega^2\}$ and $HH^*=nI$, where
$\omega=\exp(2\pi i/3)$. Call a set $T$ of rows **recoverable**
when the only ternary vectors in its complex span are the rows
of $T$ and their third-root multiples. This implies unique
completion after deleting $T$, up to ordering and third-root
scalings of the missing rows. Indeed the span is exactly the
orthogonal complement of the retained rows.

**Theorem.** For every sufficiently large power $n$ of three
the following constructions exist.

1. There is a $BH(n,3)$ with its rows partitioned into parts of
   the same absolute constant size $b_0$ such that **every**
   deletion of at most one row from each part is recoverable.
   In particular one can delete $n/b_0$ rows and choose each
   missing row independently within its part.
2. There is a $BH(n,3)$ for which a uniform set of
   $$
     t=\left\lfloor\frac{c n}{(\log n)^3(\log\log n)^2}\right\rfloor
   $$
   deleted rows is recoverable with probability $1-o(1)$,
   for an absolute $c>0$. This also holds for any smaller $t$.

The matrices in the two parts may differ. The first result is a
constant fraction with a restriction on the deletion pattern.
The second has no such restriction and its fraction tends to zero.
Both results concern individual possible new rows as well as full
completions.

The construction uses a stronger invariant. For the sets of rows
under consideration we require both recoverability and
$$
 \text{every nonzero vector in their span has support at least }
                         2n/5 .                                  \tag{1}
$$
Independent column permutations keep the supports in three copies
from aligning. Independent column phases then rule out ternary
vectors mixing these copies. This allows a recursive construction
in which the proportion of prescribed deletions stays fixed.

## 1. Passing from three copies to one matrix

There are absolute $\beta>0$ and $m_0$ with the following property.
Suppose $B\in BH(m,3)$, $m\ge m_0$, and $\mathcal D$ is any family
of sets of at most $\beta m$ rows for which both conditions hold.
Include the empty set. There is a $BH(3m,3)$ whose rows are three
copies of the index set of $B$, with both conditions holding
whenever the rows chosen in each copy belong to $\mathcal D$.

Use the three matrices $B_i$ obtained from $B$ by separate column
permutations. Let $d_i(j)$ be third roots, to be chosen later.
With $i,t\in\mathbb F_3$ put
$$
       H_{(i,a),(t,j)}=\omega^{it}d_i(j)(B_i)_{aj}.              \tag{2}
$$
This is ternary Hadamard. Summing over $t$ makes different
copies orthogonal, and within one copy the inner product is three
times the original one. A vector in a chosen span then has entries
$$
       w(t,j)=\sum_{i=0}^2\omega^{it}d_i(j) f_i(j),              \tag{3}
$$
with $f_i$ in the corresponding chosen span in $B_i$ before
column phases. For just one nonzero $f_i$ both claims follow
from the hypotheses.

We use natural logarithms and
$h(x)=-x\log x-(1-x)\log(1-x)$. All that is needed of $\beta$
is that it be sufficiently small, for instance $\beta=10^{-12}$
works below. Write $d=2/5$.

### Choosing permutations uniformly for all supports

Before permutation there are at most $\exp(2m h(\beta))$
possible supports of vectors from the chosen spans.
Indeed there are at most $\sum_{j\le\beta m}\binom mj
\le\exp(mh(\beta))$ choices of a span. In a given span, the
coordinate functionals vanishing on one vector have a basis
of at most $\beta m$ of those same functionals. Their span
determines the entire zero set. This gives the same bound for
the number of possible zero sets per span.

Permute the three column sets independently and uniformly.
There exist permutations for which, for every three such supports
of relative sizes $u_i$, each of their eight membership patterns
has relative frequency within $10^{-3}$ of the product probability
for three independent Bernoulli variables with means $u_i$.
For fixed supports this follows by generating independent
Bernoulli strings of those means and conditioning each string
on its prescribed number of ones. Each conditioning event
has probability at least $1/(m+1)$ since its count is a mode
of the binomial distribution. The elementary bounded-sum
tail bound before conditioning gives failure probability at most
$$
         16(m+1)^3\exp(-2\cdot10^{-6}m).
$$
The number of choices of three supports is at most
$\exp(6mh(\beta))$, so the assertion follows for all large $m$.
Fix such permutations.

For clarity the tail bound used here and below is
$\Pr(\sum_j(X_j-\mathbb E X_j)\ge am)\le e^{-2a^2m}$
for independent $X_j\in[0,1]$, and likewise for the lower tail.
The second derivative of $\log\mathbb E e^{tX_j}$ is the
variance under exponential weighting, at most $1/4$ since
$|X_j-1/2|\le1/2$. Integration gives the centered exponential
moment bound $e^{t^2/8}$, and Markov's inequality at $t=4a$
proves the estimate.

### Preserving support after random phases

Choose all $d_i(j)$ independently and uniformly. For fixed
$f_i$, let $l$ count the nonzero $f_i(j)$ at a column $j$.
The expected fraction of the three values in (3) that are
nonzero is bounded below, for $l=0,1,2,3$, by
$$
                   0,\quad 1,\quad 2/3,\quad 7/9 .
$$
For two inputs at most one of three relative phases can cancel
a sum. For three inputs, fix the first phase. The other two
summands have fixed nonzero lengths and must sum to a prescribed
nonzero value. The two circles intersect in at most two points,
so at most two of the nine phase pairs work.

For at least two nonzero $f_i$, every positive $u_i$ is in $[d,1]$.
Under independent membership the mean lower bound is greater
than $0.58$. Indeed this mean is affine separately in each
probability. With two active supports the expression is
$u+v-4uv/3$. With three the expression is
$\sum_i u_i-(4/3)\sum_{i<j}u_i u_j+(16/9)u_0u_1u_2$.
Testing endpoints $d,1$ gives the claim. Allowing the eight
errors of $10^{-3}$ leaves a lower bound of $0.57$.

We need this conclusion simultaneously over complex coefficients.
Fix three chosen index sets, giving a direct sum of coefficient
spaces of dimension at most $3\beta m$. If some mixed vector
violates (1), take a basis of the output coordinate functionals
vanishing on it. Thus at most $3\beta m$ positions $(t,j)$
are specified. For each possible choice of these positions expose
only the phases at their column labels $j$. In the common kernel
of the specified functionals choose any vector having at least
two active inputs, if one exists, using only the exposed phases.
If the positions were a basis for a violating vector, this chosen
vector vanishes at every output zero of the original vector.
Consequently it too violates (1).

For this fixed conditional choice the unexposed columns are
independent. Even ignoring the exposed columns, the expected
fraction of nonzero outputs is at least $0.57-3\beta$.
The lower-tail bound shows that the conditional probability of
falling below $2/5$ is at most $\exp(-0.04m)$. There are at most
$\exp(3mh(\beta))$ choices of the three input sets and at most
$\exp(3mh(\beta))$ choices of the specified output positions.
The total failure probability tends to zero.

### Excluding new ternary rows

If $w$ in (3) is ternary then inversion of the three-point
Fourier transform shows that at each $j$ there is either one
nonzero input of modulus one or three nonzero inputs of modulus
$1/\sqrt3$. Indeed three equal or three distinct roots give the
first case, and two equal with one different give the second.
In particular the unphased values $f_i(j)$ belong to the set
$$
 \{0\}\cup\mu_3\cup
            \left(\pm\frac{\omega-\omega^2}{3}\mu_3\right)
$$
of ten elements, which is invariant under third-root scaling.
For any fixed choice of input sets there are at most $10^{3\beta m}$
possible input triples, by restricting each input to a set of
coordinates determining all its coefficients.

With two active inputs their supports meet, by the permutation
property, so the inverse-transform test fails. With three active
inputs at least $(d^3-10^{-3})m>0.06m$ columns have all three
present. At each such column all three moduli must be $1/\sqrt3$.
After fixing two phases, at most one choice of the last phase
can make $w(0,j)$ ternary. Indeed two choices would produce
values at distance one, whereas two distinct third roots are
at distance $\sqrt3$. The probability for any fixed candidate
is at most $3^{-0.06m}$. Summing over candidates and sets costs
at most $\exp(3mh(\beta))10^{3\beta m}$. Together with the support
estimate this proves the recursive assertion.

## 2. A positive fraction with a prescribed pattern

Fix a power $b_0$ of three greater than $m_0$ and $1/\beta$.
Start with the Fourier matrix on the elementary abelian group
of order $b_0$, and allow any one row or none. Both properties
are immediate. Apply Section 1 repeatedly, retaining at each step
all choices allowed independently in the three copies.
The new proportion is again $1/b_0$. Every sufficiently large
power of three is $b_0 3^a$, which proves the first claim.

## 3. A starting matrix with no small exceptional sets

For a sufficiently large power $q$ of three set
$$
        b=q^2,\qquad k=\left\lfloor 10^{-2}
                         \sqrt{q/\log q}\right\rfloor .
$$
There exists a $BH(b,3)$ satisfying recoverability and (1)
simultaneously for every set of at most $k$ rows.

Use points of the affine plane $\mathbb F_q^2$ for rows and
columns. At two distinct points $x,y$ use $\epsilon_{s(x,y)}$,
where $s(x,y)$ is their direction, and put one on the diagonal.
Choose the $q+1$ variables $\epsilon_s$ independently and uniformly
in $\mu_3$ at first. We impose $\sum_s\epsilon_s=1$ at the end.
Under this condition the matrix is ternary Hadamard. Indeed let
$R_s$ indicate lying on the same line of direction $s$, including
the diagonal. The matrix is $\sum_s\epsilon_s R_s$. We have
$R_s^2=q R_s$, $R_sR_t=J$ for $s\ne t$ and
$\sum_s R_s=qI+J$. The diagonal terms in the Gram give
$q(qI+J)$ and the others give $-qJ$.

### An elementary bound for overlapping observations

Suppose zero-one variables $Y_j$, at most $b$ in number, are
functions of independent variables. Suppose each independent
variable enters at most $D$ of these functions and
$\mathbb E Y_j\le1/3$ for all $j$. Then
$$
 \Pr\left(\sum Y_j\ge b/2\right)
 \le \exp\left(-\log(3\sqrt2/4)\, b/D\right).                   \tag{4}
$$
Indeed, for nonnegative functions $g_j$ with the same dependency
condition,
$\mathbb E\prod g_j\le\prod(\mathbb E g_j^D)^{1/D}$.
Integrate one independent variable at a time, applying Hölder
to its at most $D$ factors, padding by ones. This replaces
each affected factor by its conditional $L^D$ norm, leaving
the same hypothesis on the remaining variables, and proves
the inequality by induction. Apply it to $g_j=2^{Y_j/D}$
and use Markov's inequality to obtain (4).

### Choosing coefficients before the unexposed directions

Fix a row set $S$ of size $1\le s\le k$. We want to exclude two
events on the event that the matrix is Hadamard.

* A nonzero combination of these rows has support less than $2b/5$.
* A ternary combination uses at least two nonzero coefficients.

For the first event, take a basis of the coordinate functionals
on $\mathbb C^s$ vanishing on a violating combination, specifying
at most $s$ columns. For each possible specification, expose
all directions needed to evaluate those functionals and choose
any nonzero coefficient vector in their common kernel, if possible.
As in Section 1, a basis specification for a violation forces this
choice to be a violation as well.

For the second event, choose $s$ columns whose evaluations are
independent, and prescribe their $s$ ternary outputs. Such columns
exist whenever the matrix is Hadamard. For each possible choice
expose the needed directions and solve for the coefficients,
ignoring singular systems. Retain only coefficient vectors of
Euclidean norm one with at least two nonzero entries.
The norm condition follows from row orthogonality whenever a
ternary combination actually occurs in a Hadamard matrix.

In both cases at most $s^2$ directions have been exposed. All
remaining directions are still independent and uniform because
we have not conditioned on the Hadamard event.
Choose an index $x$ of a nonzero coefficient. Ignore the following
test columns $y$.

* The $s$ selected row points.
* Points on any line through two of the selected row points.
* Points on a line through $x$ of any exposed direction.

There are at most $s+\binom s2 q+s^2 q<b/10$ ignored columns for
large $q$. At each other column the directions from the selected
rows are distinct and the direction from $x$ is unexposed.
Conditioning on all the other directions at that column, at
most one of its three possible values gives zero output.
In the second test at most one value gives a ternary output,
since the coefficient at $x$ has modulus strictly between zero
and one, and two possible outputs are at distance strictly
between zero and $\sqrt3$.

For each test column the bad event, zero output in the first
test and ternary output in the second, thus has conditional
probability at most $1/3$ given the originally exposed directions.
Each unexposed direction enters at most $s q\le kq$ test columns,
by taking the line of that direction through each selected row
point. Either violation would require at least $b/2$ bad test
columns. By (4) its probability for each specification is at
most $\exp(-\log(3\sqrt2/4) q/k)$.

The total number of specifications, including the row sets and
the prescribed ternary values, is at most
$2(k+1)^2(3b^2)^k$. With the stated choice of $k$, their combined
failure probability is $\exp(-\Omega(q/k))$.
The counts $(q/3+1,q/3,q/3)$ of $1,\omega,\omega^2$ give
$\sum_s\epsilon_s=1$ and have probability at least $(q+2)^{-2}$.
Indeed this is a most probable multinomial count, by balancing
any two counts, and there are at most $(q+2)^2$ count triples.
Thus some Hadamard realization avoids all the violations.
If a ternary vector uses only one row, its coefficient is a
third root. This proves the assertion of Section 3.

## 4. Uniform random deletion

For a target power $n$ of three choose the least power $q$ of
three at least
$$
               C(\log n)^2\log\log n
$$
for a sufficiently large absolute $C$. With $b,k$ from Section 3,
we have $b\le n$, $b\mid n$, $k/b\le\beta$ and $k\ge10\log n$
for all sufficiently large $n$. Also
$$
     \frac{k}{b}\asymp
          \frac1{(\log n)^3(\log\log n)^2}.
$$
Take the starting matrix of Section 3, now permitting up to
$k$ deletions in every copy. Iterating Section 1 gives a matrix
of order $n$ where any choice of at most $k$ deleted rows from
each of $n/b$ fixed parts is recoverable.

Choose a uniform subset of $t\le kn/(4eb)$ rows. For each part
the probability of at least $k$ deletions is bounded by
$$
          \binom bk(t/n)^k\le (ebt/(kn))^k\le4^{-k}.
$$
This follows by a union bound over specified $k$-subsets, so it
requires no independence between parts. A union bound over
$n/b$ parts tends to zero. This proves the random assertion.

The local restriction on deletions in the recursive construction
has a purpose. If an entire starting part is deleted, its span
supports other ternary orthogonal bases, since the recursive
copies apply only fixed phases, column permutations and repetitions
to that starting matrix. In particular taking a fixed starting
size in Section 2 would not by itself give constant-fraction
uniform random recovery.
