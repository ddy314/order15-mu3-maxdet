# A symmetry obstruction at order 511

[Problem 6](https://arxiv.org/pdf/2610.27175v3#page=11) asks whether a
real sign matrix can attain the Ehlich bound at any order greater than
three congruent to three modulo four. The survey gives 511 as a lower
threshold. Here is one reason to avoid large cyclic symmetries there.

**Conditional result.** If a matrix $X$ attains the bound at 511, every
prime divisor of its signed permutation automorphism group belongs to
$\{2,3,5,7\}$. In particular, an array of $7\times7$ circulant blocks
of size 73 cannot work. This leaves open equality with smaller symmetries
or with just the unavoidable simultaneous sign change.

## Fixed rows

Write $n=7m$ and $a=n-3$. The equality target for the orders tested here is

$$
G= aI + 4(I_7\otimes J_m)-J_n.
$$

Here $J_d$ is all ones. See [Browne et al., Theorems 24–25](https://arxiv.org/pdf/2104.06756#page=19).
Normalize both $XX^T$ and $X^TX$ to $G$ independently by signed
permutations. This conjugates the symmetry group.

By Cauchy's theorem it suffices to exclude elements of prime order $p>7$.
Such an element consists of signed permutations $P,Q$ with $PX=XQ$.
Both preserve $G$. Its absolute entries distinguish the seven blocks,
so the underlying permutations preserve the block partition and hence
preserve $G$ itself. All signs in either permutation must agree since
$G$ has no zero entries. Odd order forces positive signs. Both sides
have the same cycle counts by similarity via $X$, and $p>7$ implies
each block is fixed setwise. In particular $p\le m$.

Let $f_i$ count fixed rows in block $i$, $f=\sum f_i$, $h=\max f_i$.
Restrict $X$ to the fixed rows and one moving column orbit. Its $p$
columns coincide, so its squared spectral norm is $pf$. The principal
Gram on those rows is bounded above by $(a+4h)I$, by dropping the
negative all-ones term. Consequently

$$
pf\le a+4h,\qquad (7p-4)r\le a,\qquad r=m\bmod p .
$$

Indeed $f_i\equiv r\pmod p$ and $f\ge 6r+h$. If any $f_i>r$ then
$h\ge r+p$, costing at least $p(p-4)$ more in the second inequality.
At $m=73$, all 16 primes from 11 through 71 fail the second test.
Even $p=11$ gives $73\cdot7=511>508$. For $p=73$ we must have $f=0$.

## Moving orbits

When the minimum $f_i=r$ is forced there are $c=7\lfloor m/p\rfloor$
moving orbits on each side. Order each orbit by its permutation,
making the moving-by-moving part an array of circulants. Evaluate each
circulant on the same nontrivial Fourier mode $z$, a primitive $p$-th
root. The resulting $c\times c$ matrix $F(z)$ has integer-polynomial
entries in $z$. Blocks joining fixed and moving coordinates contribute
zero on this mode. Every orbit lies in one Gram block, so both all-ones
terms in $G$ vanish on the mode. Thus

$$
F(z)F(z)^*=aI_c,\qquad d(z)d(z^{-1})=a^c,\qquad d=\det F.
$$

Suppose a prime $q\ne p$ has $q^k\equiv-1\pmod p$. Then the exponent
of $q$ in $a^c$ must be even. To see this, work modulo
$\Phi_p(x)=1+x+\dots+x^{p-1}$. The determinant identity holds in this
quotient since it holds at all nontrivial $p$-th roots. After reduction
modulo $q$, the quotient is reduced because $x^p-1$ is squarefree there.
If $q\mid a^c$, Frobenius gives $d(x)^{1+q^k}=0$, hence $d(x)=0$
modulo $q$. All coefficients of the unique degree-below-$p-1$ remainder
are divisible by $q$. Dividing $d$ by $q$ removes two factors from
the right side, since the integral quotient is free over the integers.
Iteration proves the parity claim.

At $p=73$, $c=7$, $a=508=4\cdot127$, and $127^{18}\equiv-1\pmod{73}$.
The exponent of 127 is seven, a contradiction.

## Reproduction and limits

Run `python research/ehlich/symmetry.py` with standard Python 3. The
script tests prime divisors above seven for five orders of Cohn's form
$112t^2\pm28t+7$. It does not apply all other known necessary conditions.

| Order | Primes excluded by fixed rows (count) | Primes excluded by the norm | Primes above 7 left |
|---:|---:|---|---|
| 511 | 16 | 73 | none |
| 931 | 25 | none | 11, 13, 19 |
| 1099 | 27 | 31, 157 | 11, 13, 17, 19 |
| 1687 | 44 | 241 | 11, 13, 17, 19 |
| 1911 | 50 | none | 11, 13, 17, 19 |

Surviving primes need not be realizable. At 511 a next test is to
consider order seven acting transitively on the Gram blocks. The
all-ones block terms can then survive Fourier projection, so that case
requires a different determinant calculation.
