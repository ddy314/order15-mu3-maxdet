# Seberry's quaternary conjecture through compressed Legendre pairs

[Problem 8 of the survey](https://arxiv.org/pdf/2610.27175v3#page=12)
asks whether every even $n$ admits a matrix with entries in
$\{1,-1,i,-i\}$ and Gram matrix $nI$. The survey also attributes the
skew real Hadamard question (Problem 4) to Seberry. This experiment
concerns Problem 8.

**Pilot result.** At length $4p$ for odd prime $p>19$, a quaternary
Legendre pair cannot have the common multiplicative symmetry of index
at most six defined below. This excludes one construction route.
Other pairs and other constructions of quaternary Hadamard matrices
remain possible.

## A test before searching full words

A quaternary Legendre pair of length $\ell$ consists of two fourth-root
words $A,B$ with $C_A(t)+C_B(t)=-2$ for every nonzero shift modulo $\ell$,
where $C_A(t)=\sum_j\overline{A_j}A_{j+t}$. Such pairs yield
$BH(2\ell+2,4)$. See [Lebedev, §§1–2](https://arxiv.org/pdf/2609.04589)
for constructions and a different restricted search at length 76.

Set $\ell=4p$. Write indices as $(j,t)\in C_4\times\mathbb F_p$ via
the Chinese remainder theorem. Fix a subgroup of order $d$ and index
$k=(p-1)/d$ in $\mathbb F_p^\times$. In each of the four layers of
each word require invariance under $t\mapsto ht$ for all subgroup
elements $h$. There is no restriction relating different layers.

Summing the correlation equations over shifts gives
$|\sum A|^2+|\sum B|^2=2$. Each norm is even because each word has
even length. Swapping words and rotating phases independently lets
us assume sums $0$ and $1+i$.

Compress each layer to its sum. Its possible entries are
$w_j=u_j+dV_j$, with $u_j$ the root at $t=0$ and $V_j$ a sum of $k$
roots, one per coset. Denote the two length-four vectors by $a,b$.
Summing the original correlation equations over the $p$ shifts in
each residue class modulo four gives

$$C_a+C_b=(6p+2,-2p,-2p,-2p).$$

This is a necessary Gram constraint with only four shifts. Shift 3
is conjugate to shift 1. Once shifts 0 and 1 are fixed, the prescribed
word sums force shift 2. The script enumerates the first three entries
of each vector, derives the fourth from its sum and matches the two
sides by energy and complex shift 1. Each entry has odd squared norm,
so the other seven entries cost at least seven units of energy.

## Why the search stops at subgroup size ten

The excess energy above eight unit entries equals $6(p-1)=6dk$.
Assume $d>10$. A nonzero $V$ costs at least
$d^2|V|^2-2d|V|$ in excess energy.

* For odd $k$, each $V$ is nonzero by parity. The eight entries cost
  at least $8d(d-2)>6dk$ for odd $k\le5$.
* For even $k$, every nonzero $V$ has even norm at least 2. Its
  excess is at least $2d(d-1)$ because
  $|\mathrm{Re}(\overline u V)|\le |V|^2/2$ for Gaussian integers
  of even norm. Indeed, the two coordinates have the same parity,
  and either the larger absolute coordinate is at least two or both
  have absolute value one. Within each word,
  $d\sum V_j=\sum w_j-\sum u_j$ has modulus at most $4+\sqrt2<d$,
  forcing $\sum V_j=0$. Positive excess then needs at least two
  nonzero entries. Their cost $4d(d-1)$ exceeds $6dk$ for $k\le6$.

Thus only $1\le d\le10$ remains. The script checks every such
$(k,d)$ with $1\le k\le6$ and $p=kd+1$ an odd prime.

## Reproduction and interpretation

From the repository root run Python 3 with the standard library.

```sh
python research/seberry/compression.py
```

| Length | Index | Compressed pairs | Labeled assignments passing compression |
|---:|---:|---:|---:|
| 12 | 1 | 2,688 | 2,688 |
| 68 | 4 | 256 | 142,657,607,172,096 |
| 76 | 2 or 3 | 0 | 0 |
| 76 | 6 | 5,376 | 567,336,960,000,000,000,000,000 |
| 124 | 3, 5 or 6 | 0 | 0 |

The last column weights each compressed entry by the number of assignments
of its zero position and labeled cosets that produce it. Counts use the
word sums above and retain all other symmetries. At length 12 and index 1
the script independently checks all four compressed correlations and
also enumerates the full words. **None** of those 2,688 pairs passes all
eleven nonzero shifts.

At length 76 the small number of compressed pairs hides roughly
$5.67\times10^{23}$ assignments. A next test would combine this filter
with compression modulo 19 before lifting to individual words. The
order-154 matrix itself is already [listed by Zaitsev](https://www.cs.uleth.ca/~zaitsevv/quaternary.html).
The point here is to measure how much the symmetry assumption buys.
