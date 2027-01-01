# Explicit mixed-colour gaps

We verify the constants in [the rigidity theorem](mixed-rigidity.md),
following its section numbers. All decimals denote exact rationals.
Assume $n\ge10^6$ and $Q\le Q_*+0.03n$.

**Section 1.** The ordinary squared Frobenius norm bounds for
$0,1,2$ exceptions are $1.674n,1.007n,0.341n$, respectively.
Each off-diagonal Gram entry has modulus below $0.00275n$.
In the two-mixed case with $l=2$ we have $|C|>0.658n$. When $k=1$
an empty $R$ would give rank above $0.978n$ on a side of rank at
most $0.341n+4$. There are at most three distinct row leaf
neighbours, so $u<0.504n$ and $|R|>0.495n$. Both full-rank tests
follow. After orienting as in §1,
$u+k\le1.007(v+2)+2$. Hence $v>1300$ by the product bound and
the opposite degree sum exceeds $0.65n$.

For the pure side we have $|R|>0.658n$, giving the isolate as
before and $v>0.664n$. Without leaves $a-1\le0.683a$, so $a\le3$.
With leaves $u+2\le0.5115(w+1)+4$, giving $w>1800$ and remaining
degree sum above $1.9n$. Both exceed the pure budget.

**Sections 2 and 3.** Write $w_i=(T^2)_{ii}$, and work on either
side. With isolates on both sides,
$v+1\le1.007(u+1)+2$ and $(u+1)(v+1)\ge2n$. Thus $u,v\ge1.4\sqrt n$,
$x<0.00072n$ and $x(u-1)>0.990n$. The leaf test gives
$\rho<0.51$. Adding the difference between weighted and unweighted
degrees to the proof of (3) gives

$$ \sum_i(w_i-x)_+\le (1.007-0.990)n/0.49<0.035n. $$

If one side has no isolate use $x=1$ for both sides in this
estimate, since the rank comparison gives $u,v>0.978n$.
Therefore $\max w_i<0.036n$, $\|g\|^2,\|c\|^2<3.14n$ and

$$
 \sum_i w_i^2\le x\|T\|_F^2+\max w_i\sum_i(w_i-x)_+<0.002n^2.
$$

It follows that $\|B\bar c\|^2\le(3\sqrt{0.002}+\sqrt{3.14/n})^2n^2
<0.0185n^2$. In §3 the other error is at most
$3\sqrt{1.007n}\cdot3.14n<0.0095n^2$. Thus each list has total
squared deviation from $z_0$ below $0.028n$. Each has an entry
within $\sqrt{0.029}$ of $z_0$, necessarily the same $z$. Since
$|z_0|<1.78$, this exceptional link has norm three. Both
$\|a\|^2,\|b\|^2$ are below $(0.028+0.029)n/9<0.0065n$.

**Sections 4 and 5.** In (4) use $1.021n$ for the Frobenius
bound and $0.043n$ for the maximum. The error per entry in (5) is
at most

$$
 3\cdot0.043n+2\sqrt3(0.0065n+2)+6<0.152n,
$$

by expanding $X=H-\bar z e_ne_n^*$. This still forces units
of common sign since $1.021+0.152<\sqrt3$ and
$2(1-0.152)>1.5\cdot1.021$. The disagreement sum is at most
$2(1.021-1+0.152)n=0.346n$. After rephasing the row difference
in $M$ is bounded entrywise by
$\sqrt3\cdot0.346+2\cdot0.152<1$, so it vanishes. Section 5
applies unchanged.

**Section 6.** The reference loss is at most $7.5/n$ by
$-\log(1-y)\le y/(1-y)$ applied to $y=9/n^2$. If the actual loss
is at most $7.505/n$, then each eigenvalue deviation $x$ is below
$0.004$, since at that positive value
$x-\log(1+x)\ge x^2/(2(1+x))>7.505/n$. Jensen's inequality
with density $2t$ on $[0,1]$ gives

$$
 x-\log(1+x)=x^2\int_0^1\frac{t\,dt}{1+tx}
 \ge\frac{x^2}{2(1+2x/3)} .
$$

Hence $Q\le7.505(1+0.008/3)n<Q_*+0.03n$, proving the explicit
determinant gap too.
