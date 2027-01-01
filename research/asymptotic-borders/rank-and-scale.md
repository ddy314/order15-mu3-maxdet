# Two bounds on defect correction with growing auxiliary dimensions

Here $Q(H)=\|HH^*-nI\|_F^2/2$ for an order-$n$ matrix $H$
with entries of modulus one.

## 1. The rank cost of adding or deleting coordinates

Suppose $H$ and a complex Hadamard matrix $F$ of order $m$ have
square submatrices of order $\min(n,m)$ whose difference has rank
$r$. Put $d=|n-m|>0$. Then
$$
 Q(H)\ \ge\ \frac{nd^2}{2}\left(\frac{n}{r+2d}-1\right)_+ .
 \tag{1}
$$
For $m>n$, one may replace $r+2d$ by $r+d$. In particular, even
one added or deleted coordinate requires rank $\omega(\sqrt n)$
to reach $Q=o(n^{3/2})$, and rank $\Omega(n)$ to reach $Q=O(n)$.
These statements about rank do not count individual altered entries.

For $m<n$ write $H$ with northwest corner $F+E$ and northeast
block $U$, where $\operatorname{rank}E=r$. On vectors $(x,0)$
with $E^*x=U^*x=0$ the quadratic form of $HH^*$ equals $m$
times the squared norm. The space has codimension at most $r+2d$
in dimension $n$, so at most $r+2d$ eigenvalues of $HH^*$ exceed
$m$. Their positive excesses have sum at least $nd$ by the trace.
Consequently $\|HH^*-mI\|_F^2\ge n^2d^2/(r+2d)$ by Cauchy–Schwarz.
The left side is $2Q+nd^2$.

For $m>n$ write $F$ with northwest corner $H+E$ and northeast
block $U$. On $x$ with $E^*x=U^*x=0$ the form of $HH^*$ again
equals $m$ times the squared norm. This space now has codimension
at most $r+d$, so at most $r+d$ eigenvalues lie below $m$. Apply
the same argument to the negative excesses.

There is also an exact determinant bound. Set $k=r+2d$ for
$n>m$, $k=r+d$ for $n<m$ and suppose $k<n$. Then
$$
 \frac{|\det H|^2}{n^n}
 \le \left(\frac mn\right)^{n-k}
      \left(1+\frac{(n-m)(n-k)}{nk}\right)^k .
 \tag{1a}
$$
Indeed choose $n-k$ eigenvalues on the constrained side of $m$,
with average $a$. Apply the arithmetic-geometric mean inequality
separately to these and the remaining $k$ eigenvalues. The resulting
product bound $a^{n-k}((n^2-(n-k)a)/k)^k$ increases up to $a=n$
and decreases thereafter. It is thus largest at $a=m$ on the
allowed interval. In particular, for fixed $d$ and $r\to\infty$
with $r=o(n)$ the right side of (1a) is
$1-(d^2/2+o(1))/r$.

The bound applies, for example, when a compressed pattern in a
Hadamard array is altered on $r$ row-indicator directions and a
border is added. The block sizes, the number of entries changed,
and any large enlargement factor used to embed the pattern do not
occur in (1).

## 2. A scale-independent cost in the incomplete-border plane model

Consider the [affine direction construction](criterion.md) with plane order $q$,
$n=bq^2+h$, $0<h<b$, $q\equiv2\bmod3$ and
$$
 T_s\in BH(b,3),\qquad A=\sum_s T_s,\qquad
 AA^*+UU^*=A^*A+V^*V=bI_b,\qquad U^*U=VV^*=bI_h .
$$
Here the repeated border blocks $U,V$ and the common diagonal block
$F$ are ternary. These hypotheses are the exact leading identities
in the finite criterion. No upper bound on $b$ or $h$ in terms
of $q$ is required. Then
$$
 Q(H)\ \ge\ \frac{q^2(q-1)}2 b(b-h)
 \ \ge\ \frac{\sqrt3}2 q^2(q-1)b^{3/2}.
 \tag{2}
$$
In particular taking the small matrix sizes to infinity inside
this criterion cannot yield $o(n^{3/2})$. The case $h=b$ allows
a [different construction](beyond.md) that does attain this smaller scale.

Indeed set $Z=F-A$ and $L_s=T_sZ^*+ZT_s^*$. The Gram block of
distinct points of direction $s$ is $L_s$. This follows by writing
the ordinary matrix as $\sum_s B_s\otimes T_s+I\otimes Z$,
where $B_s$ is the same-line relation including the diagonal,
and using $B_s^2=qB_s$, $B_sB_t=J$ for $s\ne t$ and
$\sum_s B_s=qI+J$. Each direction has $q^2(q-1)/2$ unordered
pairs. The diagonal entries of $L_s$ are rational integers since
each is an Eisenstein integer plus its conjugate. Thus
$$
 \sum_s\|L_s\|_F^2
 \ge \left|\sum_s \operatorname{tr} L_s\right|
 =\left|bh-\|Z\|_F^2\right|.
$$
For the equality expand $\|F\|_F^2=\|A+Z\|_F^2$ and use
$\|A\|_F^2=b(b-h)$. Each entry of $A$ is zero modulo $1-\omega$
as $3\mid q+1$, so every entry of $Z$ is nonzero and has squared
modulus at least one. This proves the first inequality of (2).

Every nonzero entry of $A$ has modulus at least $\sqrt3$.
All row and column squared norms of $A$ are $b-h$ by the border
identities. Thus each absolute row and column sum is at most
$(b-h)/\sqrt3$. The spectral norm is at most this same quantity,
by the row and column sum bound. But $AA^*=bI-UU^*$ has a
nonempty eigenspace at $b$, giving $b-h\ge\sqrt{3b}$ as claimed.
