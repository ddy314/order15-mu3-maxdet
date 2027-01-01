"""Exact entrywise Hamming spheres around the repository's ternary matrices."""

from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code"))
from verify_constructions import (
    ROOT3, bareiss_det_eis, eadd, enorm, esub, exp_matrix_to_eis, gram_eis,
)


def energy(h):
    g = gram_eis(exp_matrix_to_eis(h))
    return sum(enorm(g[i][j]) for i, j in combinations(range(len(h)), 2))


def edited(h, *moves):
    result = [list(row) for row in h]
    for i, a, s in moves:
        result[i][a] = (result[i][a] + s) % 3
    return result


# The change in a single product in G[i,j], indexed by original
# exponent difference and by the shift in that difference.
DELTA = [[esub(ROOT3[(r+s) % 3], ROOT3[r]) for s in range(3)] for r in range(3)]


def moves_by_row(h):
    """Return each edit with its total energy change and its per-pair data."""
    n = len(h)
    gram = gram_eis(exp_matrix_to_eis(h))
    for i in range(n):
        moves = []
        for a in range(n):
            for s in (1, 2):
                delta = [DELTA[(h[i][a]-h[j][a]) % 3][s] for j in range(n)]
                costs = [enorm(eadd(z, dz)) - enorm(z) if j != i else 0
                         for j, (z, dz) in enumerate(zip(gram[i], delta))]
                moves.append(((i, a, s), sum(costs), delta, costs))
        yield moves


def two_edits(h, shared_only):
    """Distinct rows. A second pass on the transpose covers equal rows."""
    rows = list(moves_by_row(h))
    for i, j in combinations(range(len(h)), 2):
        for (mi, di, zi, ci) in rows[i]:
            _, a, s = mi
            x, y = zi[j]
            others = rows[j][2*a:2*a+2] if shared_only else rows[j]
            for mj, dj, zj, cj in others:
                _, b, t = mj
                if a == b:
                    # Both edits affect the same summand. Its net shift
                    # s-t is either zero or t modulo three.
                    net = 0 if s == t else rows[i][2*a+t-1][3][j]
                    cross = net - ci[j] - cj[i]
                else:
                    # Twice the real part of zi[j] * zj[i]. The second
                    # perturbation is oriented from j to i in the cache.
                    u, v = zj[i]
                    cross = (2*x-y)*u - (x+y)*v
                yield di + dj + cross, mi, mj


def check(h):
    n = len(h)
    q = energy(h)
    assert q == 15 * (n-1) // 2
    singles = [(cost, move) for row in moves_by_row(h) for move, cost, _, _ in row]
    assert len(singles) == 2*n*n
    first, edit = min(singles)
    assert first == 0 and edit[:2] == (n-1, n-1)
    assert sum(cost == 0 for cost, _ in singles) == 1
    assert min(cost for cost, _ in singles if cost > 0) == 3 * (n-6)
    assert energy(edited(h, edit)) == q + first
    assert enorm(bareiss_det_eis(exp_matrix_to_eis(edited(h, edit)))) == enorm(
        bareiss_det_eis(exp_matrix_to_eis(h))
    )
    total = 0
    best = None
    hits = 0
    for transpose in (False, True):
        matrix = list(zip(*h)) if transpose else h
        batch = None
        for cost, mi, mj in two_edits(matrix, transpose):
            total += 1
            if batch is None or cost < batch[0]:
                batch = cost, mi, mj
            if best is None or cost < best:
                best, hits = cost, 1
            elif cost == best:
                hits += 1
        assert energy(edited(matrix, *batch[1:])) == q + batch[0]
    assert total == 4 * comb(n*n, 2)
    assert best == 3 * (n-6)
    return q, first, sum(cost == first for cost, _ in singles), best, hits


def main():
    # Independently recompute every two-edit cost for a small asymmetric input.
    toy = [[0, 1, 1], [1, 2, 0], [0, 0, 2]]
    for shared_only in (False, True):
        matrix = list(zip(*toy)) if shared_only else toy
        for cost, mi, mj in two_edits(matrix, shared_only):
            assert energy(edited(matrix, mi, mj)) - energy(matrix) == cost

    cases = json.loads((ROOT / "outputs/extremizers_18.json").read_text())["classes"]
    assert len(cases) == 18
    print("class Q min_delta_1 count_1 min_delta_2 count_2")
    for case in cases:
        summary = check(case["exponents"])
        label = case["class_id"]
        expected = 84 if label < 2 else 48 if label in (8, 9, 16, 17) else 60
        assert summary[-1] == expected
        print(case["class_id"], *summary)
    h51 = json.loads((ROOT / "outputs/bw25_16.json").read_text())["H51_exponents"]
    summary = check(h51)
    assert summary[-1] == 900
    print("H51", *summary)


if __name__ == "__main__":
    main()
