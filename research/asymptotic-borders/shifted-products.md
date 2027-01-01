# Products of two shifted primes in almost every short interval

The [grid construction](almost-all-orders.md) needs ternary
Hadamard orders close to a prescribed size and in prescribed
residue classes. At scale $X$ we want intervals of length
$X^\gamma$ for arbitrarily small fixed $\gamma>0$. We use two
prime factors of very different sizes. Shifting the smaller
prime by one makes the phase in the exponential sum below
depend genuinely on both variables after factorization.

**Lemma.** Fix $0<\gamma<1/4$. Let $K=108^e$ with an integer $e\ge1$
and $\log K=o(\log X)$. There is a $\delta=\delta(\gamma)>0$
such that, with $O_\gamma(X^{1-\delta})$ exceptions, every
integer $y$ in $[X,2X]$ satisfies the following property
**simultaneously** for all residues $w\bmod K$ congruent to
one modulo three. There are primes $p,q\equiv1\bmod3$ such that
$$
 z=\frac{p+1}{2}\frac{q+1}{2}\equiv w\bmod K,\qquad
                    |z-y|\le 5X^\gamma .                      \tag{1}
$$
The threshold on $X$ can depend on the function $K(X)$.

## 1. An elementary oscillation estimate

We first record a derivative test. Write $e(u)=\exp(2\pi i u)$.
For fixed $0<\alpha<1/2$ and $A>1$ suppose $M^\alpha\le F\le M^A$,
and on an interval of length at most $M$ a real smooth phase
satisfies
$$
             |f^{(j)}(v)|\asymp_j F/M^j,\qquad 2\le j\le J .
$$
For $J$ large enough depending only on $A$,
$$
                  \sum_v e(f(v))\ll M^{1-\sigma}              \tag{2}
$$
for some $\sigma>0$ depending on $\alpha,A$. Here and below the
sum is over the integers in the interval. Constants may also
depend on the derivative comparison constants.

For $F\le M^{3/2}$ the second derivative bound gives
$O(\sqrt F+M/\sqrt F)$. Indeed $f'$ is monotone with range
of length $O(F/M)$. Put $\lambda=\sqrt F/M$. Remove where $f'$
is within $\lambda$ of an integer, counting also the adjacent
endpoints. This costs $O((1+F/M)(1+\lambda M^2/F))$ terms.
The remaining $O(1+F/M)$ intervals each contribute $O(1/\lambda)$.
For this last assertion the successive differences
$f(v+1)-f(v)$ are monotone and stay between two consecutive
integers at distance at least $\lambda$ from either. Telescope
the differences $e(f(v+1))-e(f(v))$ after division by
$e(f(v+1)-f(v))-1$. The reciprocal function has supremum and
total variation $O(1/\lambda)$ on this range, as is seen from
the cotangent formula. This proves the estimate.

For larger $F$, set $H=\lfloor M^{1/4}\rfloor$. The square of
the sum is bounded by
$$
 O(M^2/H)+O(M/H)\sum_{h=1}^H
       \left|\sum_v e(f(v+h)-f(v))\right| ,
$$
where both arguments must lie in the original interval.
This follows by averaging $H$ translates with zero extension,
applying Cauchy and expanding the square. The new phase has
the derivative bounds through order $J-1$ with parameter
$Fh/M$, by integration of the next derivative, which has
constant sign. This parameter lies between $M^{1/2}$ and
$M^{A-3/4}$. Induction, reducing the upper exponent by $3/4$
until the first case applies, proves (2).

## 2. Oscillation over shifted primes

For fixed $A>2$, uniformly in real $\xi$ and
$P^2\le |t|\le P^A$, we claim that
$$
 \sum_{p\in I}(\log p)\,e(\xi p)\,(p+1)^{it}
                    \ll_A P^{1-\sigma}                        \tag{3}
$$
for some $\sigma=\sigma(A)>0$ and any interval
$I\subseteq[P,4P]$. Throughout, $p$ denotes a prime.

Use the von Mangoldt weight $\Lambda$ on all integers.
Prime powers of higher exponent cost $O(\sqrt P\log^2 P)$
and can be removed afterwards. Let $U=P^{1/4}$, let $\mu$
be the Möbius function, and use subscripts $\le U,>U$ to
restrict the arguments of arithmetic functions. With $*$ now
denoting Dirichlet convolution and $\mathbf1$ the function
identically one, use
$$
\begin{aligned}
 \Lambda={}&\mu_{\le U}*\log
    -\mu_{\le U}*\Lambda_{\le U}*\mathbf1+\Lambda_{\le U}\\
    &+\mu_{>U}*(\Lambda_{>U}*\mathbf1).
\end{aligned}
$$
This form of Vaughan's identity follows by expanding
$\Lambda=\mu*\log$ and using $\log=\Lambda*\mathbf1$.

In the first two terms fix a divisor $d\le U^2$ from the
restricted factors. Its coefficient in the second term has
modulus at most $\sum_{a\mid d}\Lambda(a)=\log d$.
The inner sum over $v$ with $dv\in I$ has phase
$$
                    \frac{t}{2\pi}\log(dv+1)+\xi dv.
$$
Apply (2) with scale comparable to $P/d\ge\sqrt P$ and
parameter comparable to $|t|$. All derivatives from the second
on have the stated sizes. A factor $\log v$ costs at most
$O(\log P)$ by partial summation. Summing the bounds over $d$
gives a power saving. The third term vanishes.

In the last term write the factors as $m,n>U$ and split them
into dyadic ranges $m\asymp M,n\asymp N$, retaining the cutoff
$mn\in I$. Then $MN\asymp P$ and the coefficients are bounded
by $1,\log(4P)$ respectively. Apply Cauchy in $m$ and expand
the square. For $n\ne n'$ the inner sum over $m$ has phase
$$
    \frac{t}{2\pi}\log\frac{mn+1}{mn'+1}+\xi m(n-n').
$$
For $j\ge2$ its derivative of order $j$ is a fixed nonzero
constant times
$$
          t\big((m+1/n)^{-j}-(m+1/n')^{-j}\big).
$$
Thus the parameter in (2) is
$F=|t|\,|n-n'|/(MN^2)$. It is at least a constant times $M$
and at most a fixed power of $M$ since $M\gg P^{1/4}$.
The intersection of the cutoffs in $m$ is still an interval.
We obtain a bound on the squared bilinear sum of
$$
       O_A\left(M\log^2 P\,(NM+N^2 M^{1-\sigma'})\right)
$$
for some $\sigma'>0$, using the trivial bound when $n=n'$.
This saves a power of $P$ even after summing over dyadic
pieces, proving (3). Without the shift, the logarithm of the
ratio in the last phase would be independent of $m$.

A congruence restriction on $p$ to a single residue modulo any
positive integer is permitted in (3), with the same bound.
Expand its indicator as an average of additive characters and
use uniformity in $\xi$.

## 3. The longer window

Write $\beta=\gamma/20$, $P=X^\beta$, $Q=X/P$.
For the residue $w$ in (1) take
$$
\begin{aligned}
 a&=(p+1)/2\in[P,2P],   &p&\equiv1\bmod 2K,\\
 b&=(q+1)/2\in[Q/4,3Q], &q&\equiv2w-1\bmod 2K .
\end{aligned}
$$
These classes are reduced, since the second residue is odd
and congruent to one modulo three. They ensure $ab\equiv w\bmod K$.
Let $W$ be a nonnegative smooth function supported in $[-1,1]$
and at least one on $[-1/2,1/2]$. For $\nu>0$ write
$$
 S_\nu(y)=\frac1\nu\sum_{p,q}\frac{\log p\log q}{ab}
                    W\left(\frac{\log(y/(ab))}{\nu}\right).
$$
Only the specified primes are included.

For $\nu_0=X^{-3\beta}$ we have uniformly in $X\le y\le2X$
$$
                         S_{\nu_0}(y)\gg K^{-2}.               \tag{4}
$$
We use [Thorner and Zaman, Theorem 1.1 and Remark 1.3](https://arxiv.org/pdf/2108.10878).
For $R=P$ or $Q$, in an interval at scale $R$ of length
$R^{9/10}\le L\ll R$, the sum of $\log p$ over primes in
any reduced class modulo $2K$ is asymptotic to $L/\varphi(2K)$.
Indeed $\log(2K)=o(\log R)$, so the size condition of the
theorem holds with room to spare and its relative error tends
to zero. The possible exceptional real character is harmless.
Every real character modulo $2K$ is induced from a character
of conductor dividing 24. The kernel of reduction of units
modulo 3 on the three-power factor has odd order, and on the
two-power factor every unit congruent to one modulo eight is
a square. The latter follows by lifting a square root one bit
at a time, changing the root by $2^{j-1}$ to change its odd
square by $2^j$ modulo $2^{j+1}$ for $j\ge3$.
There are just finitely many primitive real characters to
consider. Their nonprincipal $L$-functions are nonzero at one,
and the omitted Euler factors have no positive real zeros.
This gives the fixed separation from one needed in Remark 1.3.

For each $a$, the interval $|\log(y/(ab))|\le\nu_0/2$
lies within the prescribed range of $b$ for large $X$.
Its length in $q$ is comparable to $Q\nu_0\gg Q^{9/10}$.
The prime sum there is $\gg Q\nu_0/K$, while the prime
sum over $p$ is $\gg P/K$. These two lower bounds prove (4).

## 4. Passing to the short window

Set $h=X^{-1+\gamma}$. We show that for some $\tau>0$ depending
only on $\gamma$,
$$
 \int_0^\infty |S_h(y)-S_{\nu_0}(y)|^2\,\frac{dy}{y}
                         \ll_\gamma X^{-\tau}.                 \tag{5}
$$
Use the functions
$$
 C(t)=\sum_p\frac{\log p}{a}\,a^{-it},\qquad
 D(t)=\sum_q\frac{\log q}{b}\,b^{-it}.
$$
After the substitution $u=\log y$, Plancherel gives the integral
in (5) as
$$
 \frac1{2\pi}\int_{\mathbb R}|C(t)D(t)|^2
       |\widehat W(ht)-\widehat W(\nu_0t)|^2\,dt ,
$$
where $\widehat W(s)=\int W(u)\exp(-isu)\,du$.
Trivially $|C(t)|+|D(t)|=O(\log X)$. For $T=X^{1-\gamma/2}<Q$,
$$
                      \int_{-T}^T|D(t)|^2\,dt\ll\log^3 X .
$$
Indeed the diagonal terms cost $O(T\log^2 X/Q)$.
The integral of a cross term before its coefficients is
$O(1/|\log(b/b')|)=O(Q/|b-b'|)$. Summing over all distinct
integers in the range gives the stated bound after including
the coefficients.

For $|t|\le P^2$ the difference of Fourier transforms is
$O(P^2\nu_0)=O(X^{-\beta})$ by the mean value theorem.
For $P^2\le |t|\le T$, (3) with $A=2/\beta$ and partial
summation for $1/a$ give $|C(t)|\ll_\gamma P^{-\sigma}$.
The two estimates and the integral bound for $D$ save a
power of $X$. Finally $hT=X^{\gamma/2}$, so the part
$|t|>T$ is $O_\gamma(X^{-1})$ by repeated integration by
parts in $\widehat W$. This proves (5).

For any integer center $y$ with no product as in (1),
$S_h(y')=0$ throughout $[y-1/3,y+1/3]$. Indeed a product
contributing there would satisfy
$|ab-y|\le(2X+1)(e^h-1)+1/3\le5X^\gamma$.
These intervals are disjoint and retain length at least
$1/3$ after intersection with $[X,2X]$. By (4) and (5) their
number is $O_\gamma(K^4 X^{1-\tau})$. Summing over at most
$K$ possible residues and using $K=X^{o(1)}$ proves the
lemma, for example with $\delta=\tau/2$.
