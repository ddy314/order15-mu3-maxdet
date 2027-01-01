"""Exact small-index two-circulant search for BH(2p,6). Standard library."""

from collections import Counter
from itertools import product
from math import isqrt


# Powers of z = exp(pi*i/3) in the basis 1, z, with z^2 = z - 1.
ROOT = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
LIMIT = 6


def row_norm(digits, d):
    """Squared modulus of 1 + d times the sum of the coset values."""
    a = 1 + d * sum(ROOT[v][0] for v in digits)
    b = d * sum(ROOT[v][1] for v in digits)
    return a*a + a*b + b*b


def word(p, generator, digits, twist=False):
    k = len(digits)
    assert (p - 1) % (2*k if twist else k) == 0
    x = [0] * p
    for j in range(p - 1):
        v = digits[j % k]
        if twist and (j // k) % 2:
            v = -v
        x[pow(generator, j, p)] = v % 6
    return x


def signature(x, shifts):
    """Flatten the two coordinates of each periodic autocorrelation."""
    out = []
    for t in shifts:
        a = b = 0
        for j, v in enumerate(x):
            s, r = ROOT[(x[(j + t) % len(x)] - v) % 6]
            a += s
            b += r
        out.extend((a, b))
    return tuple(out)


def check_pair(x, y):
    # Recompute all shifts directly, including the diagonal.
    p = len(x)
    assert len(y) == p
    sx, sy = (signature(w, range(p)) for w in (x, y))
    assert tuple(a + b for a, b in zip(sx, sy)) == (2*p,) + (0,) * (2*p - 1)


def search(p):
    generator = next(a for a in range(1, p)
                     if len({pow(a, j, p) for j in range(p - 1)}) == p - 1)
    powers = [pow(generator, j, p) for j in range(p - 1)]
    allowed = [k for k in range(1, LIMIT + 1) if (p - 1) % k == 0]
    candidates = {}
    for k in allowed:
        for digits in product(range(6), repeat=k):
            # Deduplicate words that already appeared at a smaller index.
            if any(k % m == 0 and digits == digits[:m] * (k // m)
                   for m in allowed if m < k):
                continue
            n = row_norm(digits, (p - 1) // k)
            if n <= 2*p:
                candidates[digits] = n

    possible = set(candidates.values())
    counts = Counter()
    examples = {}
    for digits, n in candidates.items():
        if 2*p - n not in possible:
            continue
        k = len(digits)
        x = word(p, generator, digits)
        # Autocorrelation is constant on the same cosets as x.
        # Expand into common shift order so different indices can match.
        sig = signature(x, powers[:k]) * ((p - 1) // k)
        counts[sig] += 1
        examples[sig] = digits

    pairs = 0
    witness = None
    for sig, count in counts.items():
        opposite = tuple(-v for v in sig)
        if opposite in counts:
            pairs += count * counts[opposite]
            witness = examples[sig], examples[opposite]
    if witness:
        check_pair(*(word(p, generator, digits) for digits in witness))
    return sum(counts.values()), len(counts), pairs, witness


def main():
    # Schumer, Table 1, case 1. The second side uses conjugation.
    check_pair(word(53, 2, tuple(map(int, "3025432313002"))),
               word(53, 2, tuple(map(int, "2105425210335")), twist=True))
    print("Verified the order-106 control")
    cutoff = LIMIT * (2*LIMIT + 2) + 1
    successes = {}
    print("p  eligible  signatures  ordered_pairs  sample_coset_digits")
    for p in range(2, cutoff + 1):
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        eligible, signatures, pairs, example = search(p)
        print(p, eligible, signatures, pairs, example or "-")
        if pairs:
            successes[p] = pairs
        if p == 67:
            assert (eligible, signatures, pairs) == (5400, 2712, 0)
    assert successes == {2: 10, 3: 36, 5: 700, 7: 8232, 11: 176, 13: 688,
                         17: 112, 19: 576, 29: 32, 31: 192, 61: 48}


if __name__ == "__main__":
    main()
