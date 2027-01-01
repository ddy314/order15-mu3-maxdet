# A family passing the integer test but missing the spectrum

The integer test allows an elementary near-minimum candidate
$m=4j^2-1$. Its small loss rules out that particular compression.
It is essential to exclude *other* compression sizes for the same
ratio. The following argument gives uniqueness over a growing range
of integer offsets.

**Theorem.** Let $j$ tend to infinity through odd primes. For every
fixed $\epsilon>0$ and every odd $1\le k\le j^{2/3-\epsilon}$,
put
$$
 m=4j^2-k,\qquad B=m^2+3j^2,\qquad R=\frac{4mj^2}{B}.
$$
For all sufficiently large $j$ this is in $(1,4/3)$, and the
*only* positive integer pair $(M,J)$ with $J\le M$ and
$$
                  R=\frac{4MJ^2}{M^2+3J^2}                  \tag{1}
$$
is $(m,j)$. This does not require parity for the competing pair.

More generally the conclusion holds for odd $j=pz$ with $p$
prime, odd $k$ coprime to $j$, and
$$
                         z^6 k^{3/2}=o(j).
$$

**Consequence.** Taking $k=1$ gives infinitely many distinct
rational numbers passing the integer and parity tests in
[the short-distance criterion](spectrum.md) but **not** attained
at any order. Indeed
$$
  \kappa=m-\frac mR=k-\frac{k^2}{4j^2}-\frac34
       =\frac14-\frac1{4j^2} \qquad (k=1).
$$
The uniform compression gap in
[the inverse theorem](second-distance.md) requires
$\kappa\ge1/4$. Uniqueness makes this a statement about $R$ itself.
These omissions occur at the integer gap scale
$$
 R=1+\frac1{4m}+O(m^{-2}).
$$
They disprove sufficiency of the bare integer test arbitrarily
close to one. They do not settle sufficiency after adding the
compression gap.

## Uniqueness of the parameters

We prove the general form. The formula for $\kappa$ before setting
$k=1$ gives the claimed interval, and $m,j$ have the same parity.
Let $g=\gcd(m,3)$, $b=B/g$, and $\ell=3/g$. Then
$$
 \gcd(B,mj^2)=g,\qquad \gcd(b,3j)=1.
$$
For the second identity, when $3\mid m$ the valuation of $B$ at
three is exactly one since $\gcd(m,j)=1$.

Write $M=h u$ and $J=h v$ with $\gcd(u,v)=1$. Equation (1) gives
$$
 h u v^2 B=mj^2(u^2+3v^2).
$$
Thus $b\mid u^2+3v^2$. Also
$\gcd(uv^2,u^2+3v^2)$ divides three, so $uv^2$ divides
$3mj^2/g$. Take $t$ a positive integer such that
$$
                 uv^2t=\ell mj^2 .                          \tag{2}
$$
Since $v\le u$ and $b\asymp j^4$, we have $u\gg j^2$ and
$v^2t\ll j^2$. Squaring (2) and using
$u^2\equiv-3v^2$, $m^2\equiv-3j^2\bmod b$ gives
$$
                 v^6 t^2\equiv\ell^2 j^6\pmod b.            \tag{3}
$$

If $p\mid v$, write $v=pw$. Then $w^2t\ll z^2$ and cancelling
$p^6$ in (3) gives $w^6t^2\equiv\ell^2 z^6\bmod b$.
Both sides are $O(z^6)=o(b)$, hence equal. Consequently
$v^3t=\ell j^3$ and (2) gives $u/v=m/j$. Now (1) fixes
$M=m$ and $J=j$.

It remains to exclude $p\nmid v$. For large $j$, one has $p>3$ and
$p\nmid z$ since $z=o(j^{1/6})$. The exponent $e$ of $p$ in $u$
is at most two by (2), and $t$ contains exactly the remaining
$2-e$ powers of $p$. Write $u=p^e c$ and $t=p^{2-e}w$.
Then (2) and (3) give
$$
 c v^2w=\ell m z^2,\qquad v^2w\ll j^e z^{2-e},\qquad
 v^6w^2\equiv\ell^2 z^{4-2e}j^{2e+2}\pmod b.                 \tag{4}
$$
The estimate uses $v^2t\ll j^2$. To reduce the powers in the
congruence put $a=8k-3$ and use
$$
 16j^4\equiv a j^2-k^2,\qquad
 256j^6\equiv(a^2-16k^2)j^2-a k^2\pmod b.                 \tag{5}
$$

* If $e=0$, then $v^6w^2\ll z^6$, while the right hand side
  of (4) is $\ell^2 z^4j^2$. Both are $o(b)$ and the latter
  is strictly larger.
* If $e=1$, (4) and (5) give
  $16v^6w^2\equiv\ell^2 z^2(a j^2-k^2)\bmod b$.
  The left hand side is $O(j^3z^3)$ and the right hand side is
  $O(z^2 k j^2)$, both $o(b)$. Equality is impossible modulo
  eight, as the right hand side is four there.
* If $e=2$, first use $b\mid u^2+3v^2$ and (5) to get
  $$
         b\mid c^2(a j^2-k^2)+48z^4v^2.
  $$
  The displayed integer is positive, and the second term is
  $O(z^4j^2)=o(b)$. Thus $c\gg j/\sqrt{k}$, giving
  $v^2w\ll j z^2\sqrt{k}$ by (4). The final congruence is
  $$
     256v^6 w^2\equiv\ell^2((a^2-16k^2)j^2-a k^2)\pmod b .
  $$
  The left hand side is $O(j^3 z^6 k^{3/2})=o(b)$ and the
  right hand side is $O(k^2j^2)=o(b)$. Again equality is
  impossible since the right hand side is four modulo eight.

This exhausts (2) and proves uniqueness.

## Counting the missed ratios

Let $\mathcal R_M$ consist of the **distinct** ratios in $(1,4/3)$
passing the integer and parity tests with some $m\le M$. Let
$\mathcal D$ be the actual set of positive distances divided by
the order, over all orders. For an absolute $c>0$ and every
sufficiently large $M$,
$$
 \frac cM\le
 \frac{|\mathcal R_M\setminus\mathcal D|}{|\mathcal R_M|}
 \le M^{-1/2+o(1)}.
$$
The upper bound is the [asymptotic construction](large-spectrum.md).
Thus the arithmetic condition suffices for a proportion tending to
one, and the exceptions grow in number at least as fast as $\sqrt M$.

Put $X=\sqrt M/2$ and take odd $z\le X^{1/10}$ and primes
$X^{4/5}<p\le X/z$. Then $j=pz\le X$ is odd, $z^6/j\le X^{-1/5}$,
and the theorem applies uniformly with $k=1$. Each $j$ determines
$p$ uniquely, and distinct $j$ give distinct ratios by uniqueness.
There are $\gg X/(z\log X)$ choices of $p$ for each such $z$.
Indeed the number of primes up to $y$ is $\gg y/\log y$ by
$2^a\le\binom{2a}{a}$ with $a=\lfloor y/2\rfloor$, since each
prime contributes a power at most $2a$ to this binomial coefficient
by the factorial valuation formula. Discarding the primes up to
$X^{4/5}$ costs at most $X^{4/5}=o(X/(z\log X))$ choices.
Summing over the odd $z$ gives $\gg X$ missed ratios. Since
$j=O(\sqrt m)$ for every candidate with $R<4/3$, there are only
$O(M^{3/2})$ ratios in all. This proves the lower bound.
