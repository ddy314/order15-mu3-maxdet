# Attainment of the ternary Barba bound at order 22

Put $\omega=e^{2\pi i/3}$ and let $D_3(n)$ denote the largest
absolute determinant over matrices of order $n$ with entries in
$\{1,\omega,\omega^2\}$. We give a certificate for
$$
                       D_3(22)^2=43\cdot21^{21}.
$$

## Four circulants

For a word $f$ of length eleven let $C(f)_{ij}=\omega^{f_{j-i}}$
with subscripts in $\mathbb Z/11\mathbb Z$. Take
$$
\begin{array}{c|c}
 a&00101222101\\
 b&00101110011\\
 c&00110011101\\
 d&11010222010
\end{array}
\qquad
 H=\begin{pmatrix}C(a)&C(b)\\C(c)&C(d)\end{pmatrix}.
$$
The target Gram $21I+J$ requires that the two autocorrelation
sums and the cross-correlation sum each be one off the diagonal.
To check it let $N_{fg}(t)$ count the residues $0,1,2$ of
$f_j-g_{j+t}$ as $j$ runs over the eleven positions. Below $344$
denotes $(3,4,4)$, and similarly for the other triples.

For the autocorrelations the first five shifts give
$$
\begin{array}{c|ccccc}
 t&1&2&3&4&5\\\hline
 N_{aa}=N_{dd}&344&533&344&155&344\\
 N_{bb}=N_{cc}&533&344&533&722&533
\end{array}
$$
and negating the shift interchanges the last two counts.
For the cross-correlations the eleven shifts give
$$
\begin{array}{c|rrrrrr}
 t&0&1&2&3&4&5\\\hline
 N_{ac}&632&362&443&443&524&335\\
 N_{bd}&245&515&434&434&353&542
\end{array}
\qquad
\begin{array}{c|rrrrr}
 t&6&7&8&9&10\\\hline
 N_{ac}&524&254&443&524&335\\
 N_{bd}&353&623&434&353&542
\end{array}
$$
In every column the triples add to $(8,7,7)$, giving inner
product $8+7\omega+7\omega^2=1$. Each row has squared norm 22.
Thus $HH^*=21I+J$ with eigenvalues 43 once and 21 with
multiplicity 21.

## Upper bound

For any ternary matrix of this order every off-diagonal Gram
entry is a nonzero Eisenstein integer, since a sum of 22 third
roots cannot have three equal counts. Its modulus is at least
one. Thus the Gram eigenvalues have sum $22^2$ and sum of
squares at least $22^3+22\cdot21=43^2+21\cdot21^2$.
We may assume they are positive.

If their maximum $u$ is at least 43, the arithmetic-geometric
mean inequality bounds their product by
$u((22^2-u)/21)^{21}$, decreasing for $u>22$.
Otherwise take the quadratic $P$ agreeing with $\log x$ at
21 and 43 and tangent at 21. Its quadratic coefficient is
negative by strict concavity. On $0<x\le43$ it majorizes
$\log x$ since the interpolation remainder has the sign of
$(x-21)^2(x-43)$ by positivity of the third derivative.
Summing this quadratic over the eigenvalues and using the
two moment bounds gives at most $21\log21+\log43$.
Both cases prove the asserted bound on the squared determinant.
