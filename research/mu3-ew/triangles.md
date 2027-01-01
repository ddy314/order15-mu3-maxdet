# A determinant bound from pairs and triples

Assume $n\equiv15\pmod{18}$ and put
$t_0=(n-6)/9$ and $k_0=(n+3)/3$. Both are integers and $t_0$ is odd.
Here an isolate is a row orthogonal to all the other rows, or a column
orthogonal to all the other columns.

**Theorem.** Suppose $n\ge10^4$, the two colourings of $H$ are pure
and there are no isolates. Then

$$
 Q(H)\ge6n-9,\qquad
 |\det H|^2\le (n^2-9)^{k_0}\big((n+3)^2(n-6)\big)^{t_0}. \tag{1}
$$

Equality in either bound forces equality in both. In suitable coordinates
each Gram perturbation divided by three consists of $k_0$ single edges
of value one and $t_0$ triangles of value minus one. The
[inverse construction](triangle-factors.md) describes exactly the
data needed to realize this pattern. We do not assume it can be realized.

The reason for counting triples is spectral. The square of the signed
adjacency matrix, minus the identity, detects the constants on certain
disjoint triples. A matrix of third roots can carry only so much mass
between the resulting spaces.

## 1. Low energy forces degrees one and two

Write $HH^*=nI+3T$, $H^*H=nI+3S$, with zero-diagonal Hermitian
Eisenstein matrices $T,S$. We have $TH=HS$. For now assume

$$ D=\|T\|_F^2=\|S\|_F^2=2Q/9\le 3n/2. $$

Let $d_i=(T^2)_{ii},d'_j=(S^2)_{jj}$, all at least one. On either
side a vertex of weighted degree one exists, since the average is
below two. Every leaf has a unit edge, since at any row leaf and
opposite column leaf the intertwining equation equates the two
moduli. For $d=d_i$ the squared norm of row $i$ of $TH$ gives

$$
 (n-3\sqrt D)d\le nd+3(T^3)_{ii}
 \le\sum_j\min(d,d'_j)^2\le n+(d+1)(D-n).
$$

The first inequality uses $\|T\|_{\rm op}\le\sqrt D$, the second uses
$TH=HS$ and the triangle inequality on both sides, and the last uses
$\min(d,z)^2-1\le(d+1)(z-1)$ for $z\ge1$.
Thus $d\le D/(2n-D-3\sqrt D)<4$, also on the other side. Since the
smallest nonunit squared modulus is three, the leaf observation shows
that every nonzero entry is a unit in $\pm\mu_3$.

We claim that all edges incident to any given vertex have the same sign.
Suppose $T_{ac}=1$ and $T_{bc}=-1$ after multiplying rows by third
roots. In

$$ HSH^*=nT+3T^2 $$

subtract entry $bc$ from entry $ac$ and take real parts. The left side
is at most $3/2$ per oriented edge of $S$, and zero on edges starting
at $j$ with $H_{aj}=H_{bj}$. There are at least $n/3-2$ such $j$,
by taking the real part of the inner product of rows $a,b$, whose
modulus is at most three. Each has positive degree. Thus

$$
 2n-18\le \tfrac32(D-n/3+2)\le 7n/4+3 ,
$$

which is impossible. Use the adjoint for the opposite support.

Reducing $TH=HS$ modulo $1-\omega$ now gives one common residue
$\epsilon=\pm1$ for the row sums of $T$ and column sums of $S$,
determined by any leaf. Degree three would give residue zero.
Degree one has sign $\epsilon$, and degree two has sign $-\epsilon$.
Thus the components are pairs and cycles.

## 2. The triples and their constants

A column in an opposite pair belongs to $\ker(T^2-I)$.
There are $2n-D\ge n/2$ such columns. On a cycle of length $a$,
successively remove the phases of the edges on the infinite path
covering the cycle. The resulting coordinates satisfy
$x_{i+a}=\eta x_i$ with $\eta\in\mu_3$ determined by the phase around
the cycle. For an eigenvector of $\epsilon T$ with eigenvalue
$\lambda=\pm1$, we have $x_{i-1}+x_{i+1}=-\lambda x_i$, hence
$x_{i+3}=\lambda x_i$. In particular every vector in the indicated
kernel has period six on the path. If $a$ did not divide six, two
distinct rows would agree after fixed rephasing on at least $n/2$
columns, impossible since at most $n/3+2$ agreements are available.
Thus $a=3$ or 6. Since these columns have no zero entries,
$\eta^{6/a}=1$ implies $\eta=1$.

Normalize all phases, including in the opposite support. Write
$M=\epsilon T$ and $M'=\epsilon S$. On a pair the normalized
matrix exchanges its endpoints. On a triangle it is $I_3-J_3$.
On a hexagon group the even and odd vertices separately, aligning
antipodes. Its matrix is

$$
\begin{pmatrix}0&I_3-J_3\\I_3-J_3&0\end{pmatrix}.
$$

Thus $M^2-I$ vanishes on pairs and equals $J_3$ on each triple,
counting two triples per hexagon. The intertwining with $H$ maps the
space of triple constants on one side onto that on the other,
since $H$ is invertible by the degree bound. Their common dimension
is $q=t+2h$, where $t,h$ count triangles and hexagons. The counts
agree on both sides, since the eigenvalue two of $M$ has multiplicity
$h$. With $k$ pairs we have

$$
 n=2k+3q,\qquad D=n+3q .
$$

In orthonormal bases of normalized triple indicators the restriction
of $H$ is a matrix $Z$ of order $q$ satisfying

$$ ZZ^*=nI_q-6\epsilon P, $$

where $P$ fixes the $t$ triangle coordinates and swaps the two
coordinates of each hexagon. Every entry of $Z$ is a sum of three
third roots. Indeed each three-square block between triples has
constant row and column sums by intertwining $M^2-I$ with $M'^2-I$,
and this common sum gives its coefficient.

As $n$ is odd, $q$ is positive and odd. Every row of $Z$ gives
$n-6\le9q$. This proves $q\ge t_0$ and $Q\ge6n-9$.
If $q=t_0$, there are no hexagons since their row norms squared
would equal $n$. Also $\epsilon=1$ and every three-square block
between triangles is constant, by equality in the triangle inequality.

## 3. Comparison of determinants

Put $p=n^2-9$ and $r_\pm=(n\pm3)^2(n\mp6)=n^3-27n\mp54$.
A pair contributes $p$ to the Gram determinant, a triangle
$r_\epsilon$, and a hexagon $r_+r_-$ by the displayed matrices.
Equality in the energy bound therefore gives equality in (1).
Otherwise $q\ge t_0+2$ by parity, and

$$
 |\det H|^2\le p^{(n-3q)/2}r_-^q
 \le p^{k_0}r_+^{t_0}
   \left(\frac{r_-}{r_+}\right)^{t_0}\frac{r_-^2}{p^3}
 <p^{k_0}r_+^{t_0}.
$$

Indeed $p^{3/2}\ge n^3-13.5n$ by convexity, so
$r_-/p^{3/2}\le1-13/n^2$. Also
$t_0\log(r_-/r_+)\le108t_0/r_+<13/n^2$.

Finally, if $D>3n/2$, then $Q>27n/4$. The
[moment inequality](third-moment.md) with
$\operatorname{tr}((HH^*-nI)^3)\le(2Q)^{3/2}$ gives, for nonsingular $H$,

$$
 -\log(|\det H|^2/n^n)\ge
 \frac{Q/n^2}{1+2\sqrt{2Q}/(3n)}>6.5/n ,
$$

using monotonicity of the displayed fraction. The reference on
the right of (1) has loss at most $(6n-9)/(n^2(1-6/n))<6.1/n$
by the integral formula there, since its eigenvalue deviations have
modulus at most $6/n$. This proves strictness in this range too.
