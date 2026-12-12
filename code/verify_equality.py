#!/usr/bin/env python3
"""Exhaust the paired factors at equality and check all permutation witnesses."""
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lean/scripts"))
import generate_fano_factors as fano


def check_normalization():
    # Seven lines of size three, with any two intersecting in a single point.
    lines = fano.LINES
    assert len(lines) == 7 and all(len(line) == 3 for line in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    # A spanning tree lets pair swaps prescribe every indicated orientation.
    edges = [(i, 7+j) for i, places in enumerate(fano.ORIENTATION_PLACES) for j in places]
    assert len(edges) == 13 and all(j-7 not in lines[i] for i, j in edges)
    seen = {0}
    for _ in range(13):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    assert len(seen) == 14


def pair_permutation(perm, flips):
    result = [2*perm[i] + (k ^ flips[i]) for i in range(7) for k in range(2)] + [14]
    assert sorted(result) == list(range(15))
    return result


def decode(table):
    matrix = []
    for word in table:
        assert 0 <= word < 9**7
        cells = [divmod(word // 9**j % 9, 3) for j in range(7)]
        for k in range(2):
            matrix.append([pair[k ^ side] for pair in cells for side in range(2)] + [2])
    return matrix + [[0]*15]


def main():
    check_normalization()
    options = list(map(fano.build_row_options, range(7)))
    tables = fano.enumerate_tables(options)
    witnesses = fano.representative_witnesses(tables)
    reps = fano.read_representatives()
    out = ROOT / "outputs"
    classes = json.loads((out / "extremizers_18.json").read_text())["classes"]
    assert len(classes) == 18 and len({tuple(a["triple_moment_signature"]) for a in classes}) == 18
    for i, rec in enumerate(classes):
        e = rec["exponents"]
        sign = (-1)**(i % 2)
        assert e == [[sign*v % 3 for v in row] for row in reps[i//2]]
        # The distinguished last row and column must be invariantly identifiable.
        for rows in (e, list(zip(*e))):
            colors = [sum(row) % 3 for row in rows]
            assert len(set(colors[:-1])) == 1 and colors[0] != colors[-1]
    counts = [0]*9
    for table in tables:
        rep, p, q, r, c = witnesses[table]
        rows = pair_permutation(p, r)
        cols = pair_permutation(q, c)
        assert decode(table) == [[reps[rep][i][j] for j in cols] for i in rows]
        counts[rep] += 1
    assert all(counts) and len(set(tables)) == len(tables) == 141
    (out / "equality_search.json").write_text(json.dumps({
        "row_choices": list(map(len, options)),
        "normalized_tables": len(tables),
        "tables_by_representative": counts,
        "checked_permutation_witnesses": len(witnesses),
        "classes_including_conjugates": len(classes)
    }, indent=2) + "\n")
    print(f"Verified all {len(tables)} normalized factors, nine representatives and their conjugates.")


if __name__ == "__main__":
    main()
