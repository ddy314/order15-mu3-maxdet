# What happens at Hamming distance close to the order?

Use the notation of the [distance theorem](separation.md). Let $X,Y$ be ternary
matrices of order $n$, $D=Y-X$, $t=d(X,Y)$ and
$E=\max(Q(X),Q(Y))$. Put
$$
\Delta=|t-n|+\sqrt E .
$$
Suppose $\Delta=o(n)$. For instance, this holds when the two absolute determinants divided
by the Hadamard bound tend to one and the matrices differ at $n+o(n)$ sites.

There are **three possibilities**, after passing to a subsequence.

1. Up to $O(\Delta)$ exceptional entries, $D$ is one rectangular
   rank-one change.
2. Up to $O(\Delta)$ exceptional entries, $D$ consists of three
   equal-sized rectangular rank-one changes, disjoint in both rows
   and columns. On all nine blocks the phases are prescribed
   up to row and column scalings and $O(\Delta)$ exceptions.
3. The operator norm satisfies $\|D\|_{\rm op}=O((n\Delta)^{1/4})$.
   In this case even an approximation by matrices of rank
   $o(\sqrt{n/\Delta})$ loses asymptotically all of $\|D\|_F^2$.

In the first two cases a unitary differing from the identity by
rank one or three, respectively, carries $X$ to within
$O(\sqrt{\Delta})$ of $Y$ in Frobenius norm. For exact ternary
Hadamard matrices at distance exactly $n$, *only* the first two
cases occur, with no errors. The third case really occurs for
near-optimal determinants, even with $X$ exactly Hadamard and $t=n$.
If both matrices are exactly Hadamard, a
[separate argument](second-distance.md) recovers complete rectangles
throughout $n\le t<4n/3$ and determines the next distance for
powers of three.

Here a rectangular change on $I\times J$ means the entries of $X$
there are $\alpha_i\beta_j$ and the entries of $Y$ are
$\rho\alpha_i\beta_j$, where all phases are third roots and
$\rho\ne1$. The multiplier is the same for every rectangle. A
nonzero edit outside the proposed rectangles also counts as an
exception. This is a description of entries, without any assertion
that correcting the exceptions produces exact Hadamard matrices.

## 1. A counterexample to bounded rank

Let $q=3^k$, $n=q^2$, and index both rows and columns by pairs of
vectors in $\mathbf F_3^k$. Set
$$
X_{(a,b),(c,d)}
=\omega^{a\cdot d-b\cdot c+2\mathbf1_{a\ne c}},
\qquad Y=X+(\omega-1)I.
$$
The diagonal of $X$ is one. It is Hadamard, by summing row inner
products first over $d$ if the first indices differ, and otherwise
over $c$. Off the diagonal $X_{ij}X_{ji}=\omega$ unless $a=c$,
when the product is one. Expanding $YY^*$, the new off-diagonal
inner products thus have modulus zero or three respectively. Hence
$$
t=n,\qquad Q(Y)=9n(q-1)/2=o(n^2),\qquad D=(\omega-1)I.
$$
In particular no bounded-rank correction explains this difference
even to $o(\sqrt n)$ accuracy in Frobenius norm. Its $n$ singular
values are all $\sqrt3$. A union of a bounded
number of rectangular rank-one changes cannot explain it up to
$o(n)$ edited entries either.

## 2. The exact trade theorem

First suppose $E=0$ and $t=n$. The identity
$$nD+YD^*X=(YY^*-nI)X-Y(X^*X-nI) \tag{1}$$
gives equality in the triangle inequality at each changed site.
Writing $e=(i,j),f=(k,l)$ for two such sites, we obtain
$$Y_{il}\overline{D_f}X_{kj}=-D_e. \tag{2}$$
In particular all multipliers $Y_e/X_e$ must be the same root
$\rho\ne1$. Indeed opposite nontrivial multipliers would require
$Y_{il}X_{kj}=-X_eX_f$. For the common multiplier, (2) becomes
$$Y_{il}X_{kj}=\rho X_{ij}X_{kl}. \tag{3}$$
Interchanging $e,f$ shows that the other two corners are either
both changed or both unchanged. In particular three changed corners
force the fourth. Hence the support is a disjoint union of complete
bipartite components $I_s\times J_s$. Within a component (3)
says exactly that all two-by-two minors vanish. Rephase to make
$X$ constant one there. Between different components (3) now
forces constant cross blocks with values $B_{st},B_{ts}$ satisfying
$B_{st}B_{ts}=\rho$. Put $B_{ss}=1$.

In fact the heights $h_s=|I_s|$ are all equal, and likewise the
widths $w_s=|J_s|$. Compress $X$ between the orthonormal sets of
normalized indicators of these row and column parts. The compression
has entries $\sqrt{h_s w_t}\,B_{st}$ and norm at most $\sqrt n$.
Thus $h_s\sum_t w_t\le n$ for every $s$. Since $\sum h_s w_s=n$,
even the maximum height equals the weighted average, proving the
first assertion. Apply the transpose for the second.

Write $m$ for the number of components. Now $mhw=n$ and
$\|B\|_{\rm op}\le\sqrt m$. All entries have modulus one, so $B$
is Hadamard. The following small arithmetic fact is decisive.

**Lemma.** If $B$ is a ternary Hadamard matrix with diagonal one
and $B_{st}B_{ts}=\rho$ off the diagonal, then $m=1$ or $3$.
In the latter case diagonal conjugation by third roots makes
all off-diagonal entries $\bar\rho$.

Indeed $C=\rho(B-I)$ is Hermitian, and $BB^*=mI$ gives
$C^2-C=(m-1)I$. Its possible eigenvalues are
$(1\pm\sqrt{4m-3})/2$. Since its trace is zero,
$d=\sqrt{4m-3}$ is rational and hence an integer, and $m/d$ is the
difference of the multiplicities. Thus $d$ divides $4m-d^2=3$.
At $m=3$, $C+I$ is positive of rank one with diagonal one, giving
the claimed phases. The diagonal conjugation preserves both
diagonal-block values.

Both sizes occur. At $m=1$ take a row phase change. At $m=3$
take $B$ as in the lemma and change its diagonal to $\rho$.
More generally, tensor $B$ with the Fourier matrix of
$\mathbf F_3^a\times\mathbf F_3^b$. In that factor choose the
all-one rectangle on rows $(u,0)$ and columns $(0,v)$.
Change its three copies in the diagonal blocks by $\rho$.
The unitary argument in Section 5 verifies these examples for
arbitrary nonnegative $a,b$.

## 3. Near equality makes the edit degrees nearly uniform

Return to $\Delta=o(n)$. We give the quantitative support argument,
including the case where the number of components grows. The conclusion
will be disjoint rectangles with reference sizes $h,w$ and actual
sizes $h_s,w_s$ between half and twice those sizes, satisfying
$$
\sum_s \big(w_s|h_s-h|+h_s|w_s-w|\big)=O(\Delta). \tag{4}
$$
The discrepancy from the prescribed rectangular changes is $O(\Delta)$
entries. In particular $mhw=n+O(\Delta)$.

For changed sites $e,f$ the number
$-Y_{il}\overline{D_f}X_{kj}/D_e$ is a sixth root of unity. Its real
part falls short of one by at least $1/2$ if (2) fails. Put $b_e$
equal to the fraction of the $t$ choices of $f$ for which (2) fails.
Writing $F$ for the right side of (1), comparison at every changed
entry gives
$$
\frac t2\sum_e b_e
\le t(t-n)+\sqrt{t/3}\,\|F\|_F
=O(n\Delta).
$$
Here $\|F\|_F\le2\sqrt{2E(n+\sqrt{2E})}$ by the operator norm
estimate in the distance theorem. Thus $\sum_e b_e=O(\Delta)$.
Choose the more frequent multiplier $\rho$. All but $O(\Delta)$
edits have this multiplier since opposite multipliers always fail.

Give a changed site of multiplier $\rho$ weight
$g_e=(1-1000 b_e)_+$ and all other sites weight zero. Call the
positive-weight sites good. Then
$$
s=\sum_{ij}g_{ij}=n+O(\Delta),\qquad
t-s=O(\Delta).
$$
Write $r_i,c_j$ for the weighted row and column sums of $g$ and
$w=\max r_i,\ h=\max c_j$. We claim
$$
\sum_j c_j(h-c_j)=O(h\Delta),\qquad
\sum_i r_i(w-r_i)=O(w\Delta). \tag{5}
$$

Consider a column $j$ attaining $h$. Test the rows of $Y$ against
the vector with entries
$$
z_l=\sum_k g_{kl}\rho X_{kl}/X_{kj}.
$$
It has squared norm at most $\sum_l c_l^2$. For each good $(i,j)$
the real part of the inner product of $Y_{i,*}/X_{ij}$ with $z$
is at least $s-\tfrac32tb_{ij}$ by (3). Its square is at least
$s^2g_{ij}$ since $t/s\to1$. Consequently
$$
hs^2\le(n+\sqrt{2E})\sum_l c_l^2.
$$
Subtract from the trivial bound $\sum_l c_l^2\le hs$ to obtain (5).
For the row version, at a maximizing $i$ use the vector with entries
$\sum_l g_{kl}\rho X_{kl}/Y_{il}$ to test the columns of $X$.
The weights are useful here. Discarding all edits with moderately
many errors would sacrifice the linear dependence on $\Delta$.

## 4. From common neighbours to rectangles

Measure the distance between rows of $Y$ by
$$
d(i,k)=\min_{\lambda\in\mu_3}
\frac1s\sum_l c_l\,\mathbf1_{Y_{il}\ne\lambda Y_{kl}} .
$$
This satisfies the triangle inequality. If $i,k$ share a good
column $j$, then by (3)
$$
d(i,k)\le 2(b_{ij}+b_{kj})\le 0.004 . \tag{6}
$$
In fact the indicated alignment is by $X_{ij}/X_{kj}$, since the
same value of $\rho X_{al}/X_{aj}$ tests both rows at site $(a,l)$.

For any fixed row $i_0$ and any set $U$ of rows we have
$$
|U|-3\sum_{i\in U} d(i,i_0)\le (1+O(\Delta/n))h. \tag{7}
$$
Test $Y$ against $(c_lY_{i_0l})_l$ as above. Each squared inner
product divided by $s^2$ is at least $1-3d(i,i_0)$ and the total
is at most $(n+\sqrt{2E})h/s$.

Keep columns with $c_j\ge0.9h$, losing only $O(\Delta)$ edits by
(5) and $t-s=O(\Delta)$. Join two kept columns if they share a
good row. This adjacency, including equality, is transitive. Indeed
for any chain of three columns, the union of their good row sets
lies within distance $0.008$ of any row in the middle set by (6).
Thus the union has size at most $1.04h$ by (7). Since each set has
at least $0.9h$ rows, the outer sets intersect. In each resulting
group $J$, all pairs of columns meet. Its union $U$ of good row
sets likewise has size at most $1.04h$. Any two columns in $J$
share at least $0.7h$ rows, and $|J|\le 2w$ by comparing its weight
with $|U|w$. The row unions of different groups are disjoint.

In $U$ keep only rows with $r_i\ge0.9w$ and at least $w/2$ good
neighbours in $J$, obtaining a set $I$. This loses $O(\Delta)$
edits in total. The first restriction uses (5), and any further lost
row has weight at least $0.4w$ on previously discarded columns.
Drop groups with $I$ empty. All but $O(\Delta)$ edits now lie at
good sites in the disjoint rectangles $I\times J$.

We next check that the number of holes is also $O(\Delta)$.
For a group put
$$
B_J=\sum_{j\in J}\sum_{i:g_{ij}>0} b_{ij}.
$$
Some $i_0\in I$ satisfies
$\sum_{i\in I}d(i,i_0)=O(B_J/w)$. Here is the averaging argument.
Pick two independent uniform rows of $I$, choose independently a
uniform good neighbour in $J$ of each, then choose a uniform row
shared by those columns. The two applications of (6) along this
path involve four error fractions. Each endpoint incidence has
probability at most $2/(|I|w)$, and each middle incidence has
probability at most $2/(0.7hw)$. Since $|I|\le1.04h$, averaging
and then fixing one endpoint proves the assertion. Now (7) and
$|J|\le2w$ give
$$
\sum_{I,J}|J|(|I|-h)_+
=O\left(\frac{\Delta}n\sum_{I,J}|J|h+\sum_J B_J\right)=O(\Delta).
$$
By (5), $\sum_{j\ \rm kept}(h-c_j)=O(\Delta)$. The total weight
deleted from kept columns is $O(\Delta)$ as well. Hence
$\sum_{I,J}|J|(h-|I|)_+=O(\Delta)$, and the total area differs from
the retained weight by $O(\Delta)$. This proves the bound on holes.
Likewise $\sum_{I,J}|I|\big|\,|J|-w\,\big|=O(\Delta)$ by (5) for kept rows,
the deleted weight and the holes. Discard any rectangles with height
below $h/2$, of total area $O(\Delta)$. This gives (4).

Finally the good sites of each retained rectangle have consistent
phases. Align each row $i$ to a fixed row of its group within
distance $0.008$, writing the alignment as $\alpha_i$. For two rows
sharing a good column $j$ this forces
$X_{ij}/X_{kj}=\alpha_i/\alpha_k$ by (6). Two different phases cannot
both agree on more than half the weight. Thus one can choose $\beta_j$
so that $X_{ij}=\alpha_i\beta_j$ on all retained good sites.
This proves the rectangular approximation.

## 5. From rectangles to a unitary

Rephase to make the two diagonal-block values $1,\rho$ up to the
exceptional sites. Pick two diagonal blocks $s,t$ independently
and uniformly, then choose sites $(i,j)$ and $(k,l)$ independently
and uniformly in the respective blocks. Since every block has area
comparable to $n/m$, each pair of sites has probability $O(1/n^2)$.
Thus except with probability $O(\Delta/n)$ both sites are good and
satisfy (3). Also the probability of $s\ne t$ and $Y_{il}\ne X_{il}$
is $O(\Delta/n)$, since only $O(\Delta)$ changes lie outside the
diagonal blocks and each cross site has probability $O(1/(mn))$.

For fixed distinct $s,t$ let $p_{st}$ be the conditional probability
that $X_{il}X_{kj}\ne\rho$. We have $\sum_{s\ne t}p_{st}=O(m^2\Delta/n)$.
The two factors are independent uniform samples from their blocks.
Fixing one sample by averaging and using the product relation again
gives constants $B_{st},B_{ts}$ with $B_{st}B_{ts}=\rho$,
correct outside fractions at most $p_{st}$ and $2p_{st}$, respectively.
Put $B_{ss}=1$. With $p_{ss}$ the error fraction on diagonal block
$s$, we still have $\sum_{s,t}p_{st}=O(m^2\Delta/n)$.

We show that either $m=1,3$ or $m^2\Delta/n$ is bounded below by
an absolute positive constant. Let $U,V$ have as columns the
normalized indicators of the row and column parts and put
$W=U^*XV/\sqrt n$. Then
$$
\|W\|_{\rm op}^2\le1+\sqrt{2E}/n,\qquad
\sum_{s,t}|\sqrt m\,W_{st}-B_{st}|=O(m^2\Delta/n).
$$
Indeed each scaled entry equals the mean on its block times
$\sqrt{mh_sw_t/n}$. These factors are bounded, and their total
absolute deviation from one is $O(m^2\Delta/n)$ by (4) and
$mhw=n+O(\Delta)$. Here (4) gives
$\sum_s(|h_s/h-1|+|w_s/w-1|)=O(m\Delta/n)$.

Consequently each entry of $WW^*-BB^*/m$ is $O(m\Delta/n)$, by
expanding a row inner product and using boundedness of the scaled
entries. The positive semidefinite matrix
$(1+\sqrt{2E}/n)I-WW^*$ has diagonal $O(m\Delta/n)$, so its
off-diagonal entries obey the same bound. Every off-diagonal entry
of $BB^*$ is therefore an Eisenstein integer of modulus
$O(m^2\Delta/n)$. If $m^2\Delta/n$ is sufficiently small then
$B$ is Hadamard, giving $m=1$ or $3$ by the lemma.

In the remaining case $m\gtrsim\sqrt{n/\Delta}$, the rectangular
approximation is a direct sum of rank-one blocks of squared operator
norms $3h_sw_s=O(n/m)$. The Frobenius norm of its error is
$O(\sqrt\Delta)$. Hence
$$
\|D\|_{\rm op}=O(\sqrt{n/m}+\sqrt\Delta)=O((n\Delta)^{1/4}).
$$
Projection onto any space of dimension $o(\sqrt{n/\Delta})$
then captures only $o(n)$ of the squared Frobenius norm $3t$.

Finally suppose $m=1$ or $3$. Shrinking every rectangle to the
minimum height and minimum width among them costs $O(\Delta)$
entries by (4). Denote these common integer sizes by $h,w$, so
$mhw=n+O(\Delta)$. Keep the same $B$ and update $U,V$ to use the
smaller parts. There are only $O(\Delta)$ exceptional entries on
all the blocks together, giving

$$
U^*XV=\sqrt{hw}\,B+O_F(\Delta/\sqrt n),\qquad
D=(\rho-1)\sqrt{hw}\,UV^*+O_F(\sqrt\Delta),
$$
where $O_F$ bounds the Frobenius norm. The lemma determines the
cross phases.

Put $B'=B+(\rho-1)I$. It too is Hadamard since
$B'B'^*=I-C+C^2=BB^*$ for $C=\rho(B-I)$. The unitary
$$
L=I-UU^*+U(B'B^*/m)U^*
$$
has $\operatorname{rank}(L-I)=m$, since
$B'B^*/m-I=(\rho-1)B^*/m$ is invertible. We claim
$\|Y-LX\|_F=O(\sqrt\Delta)$. Indeed
$$
\|U^*X-\sqrt{hw}\,BV^*\|_F^2
\le m(n+\sqrt{2E})-hwm^2+O(\Delta)=O(\Delta)
$$
by expanding the square and using the compression above. Substituting
in $(L-I)X$ proves the claim. Undoing the row and column phases
just conjugates $L$ by a diagonal unitary. For exact distance-$n$ trades the
same computation gives $Y=LX$ exactly. Conversely it applies to
any Hadamard $X$ with the prescribed exact cross blocks and $mhw=n$,
so changing just the indicated rectangles gives another Hadamard
matrix. This proves the examples in Section 2 as well.
