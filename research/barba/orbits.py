"""Small orbit tests for the real Barba equality designs at 85 and 145."""

from itertools import combinations, combinations_with_replacement, permutations, product


def dot(row, other):
    return sum(a * b for a, b in zip(row, other))


def quotient_types(p, k, lam):
    """Possible sorted weights across five p-cycles."""
    assert p**2 > 10 * p - 1  # fixed rows impossible by the rectangle bound
    return [
        row for row in combinations_with_replacement(range(p + 1), 5)
        if sum(row) == k and dot(row, row) == k - lam + p * lam
    ]


def check_85():
    rows = quotient_types(17, 36, 15)
    assert rows == [(4, 7, 7, 9, 9), (5, 5, 8, 9, 9)]
    ordered = {perm for row in rows for perm in permutations(row)}
    pairs = sum(dot(r, s) == 17 * 15 for r in rows for s in ordered)
    print(f"85: {len(rows)} row types, {pairs} compatible pairs")
    assert pairs == 0


def check_145():
    rows = quotient_types(29, 64, 28)
    allowed = [r for r in rows if all(x % 7 in (0, 1) for x in r)]
    assert len(rows) == 5 and allowed == [(8, 14, 14, 14, 14)]

    # Multiplication by 2^4 has order seven modulo 29.
    reps = (1, 2, 4, 8)
    orbits = [frozenset(r * pow(2, 4 * i, 29) % 29 for i in range(7))
              for r in reps]
    assert all(len(o) == 7 for o in orbits)
    assert set().union(*orbits) == set(range(1, 29))
    small = [o | {0} for o in orbits]
    large = [a | b for a, b in combinations(orbits, 2)]
    supports = small + large

    # H-invariance makes one shift per orbit sufficient, including {0}.
    corr = {
        (a, b): tuple(sum((x + t) % 29 in b for x in a) for t in (0,) + reps)
        for a, b in product(supports, repeat=2)
    }

    def compatible(r, s, at_zero=28):
        vectors = [corr[a, b] for a, b in zip(r, s)]
        return tuple(map(sum, zip(*vectors))) == (at_zero, 28, 28, 28, 28)

    # Normalize only the first row by scaling and permuting column orbits.
    first = [(small[0],) + tail
             for tail in combinations_with_replacement(large, 4)]
    first = [r for r in first if compatible(r, r, 64)]
    candidates = [(a,) + tail for a in small for tail in product(large, repeat=4)]
    good = [r for r in candidates if compatible(r, r, 64)]
    # Other rows must place the small block in a different column.
    pool = [r[1:j + 1] + r[:1] + r[j + 1:] for r in good for j in range(1, 5)]
    pairs = triples = 0
    for r in first:
        next_rows = [s for s in pool if compatible(r, s)]
        pairs += len(next_rows)
        triples += sum(compatible(s, t) for s, t in combinations(next_rows, 2))
    print(f"145: {len(rows)} row types, {len(allowed)} with multiplier")
    print(f"145: {len(good)} rows with small block first, {len(first)} normalized")
    print(f"145: {pairs} compatible extensions, {triples} triples")
    assert (len(good), len(first), pairs, triples) == (1296, 30, 218, 0)


if __name__ == "__main__":
    check_85()
    check_145()
