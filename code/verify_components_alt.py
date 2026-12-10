#!/usr/bin/env python3
"""Independent graph-first cross-check for Section 3.5 (rho_D > 0.697, u_D <= 14).

Compiles and runs code/verify_components_alt.cpp (which starts from unweighted
connected simple graphs inductively from K_1 up to v=10 and enumerates spanning-tree
+ chord labellings with Fischer prefix pruning) and verifies exact set equality of
all (canonical_graph, charpoly) pairs against enumerate_components.cpp.
"""
import subprocess
import time
from collections import defaultdict
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def graph_canon_bits(k, edges):
    adj = [[0] * k for _ in range(k)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = 1
    degs = [sum(row) for row in adj]
    vtypes = [(degs[i], tuple(sorted(degs[j] for j in range(k) if adj[i][j]))) for i in range(k)]
    buckets = defaultdict(list)
    for i, vt in enumerate(vtypes):
        buckets[vt].append(i)
    groups = [buckets[vt] for vt in sorted(buckets)]
    best = None

    def gen(gi, cur):
        nonlocal best
        if gi == len(groups):
            bits = 0
            bit = 0
            for i in range(k):
                for j in range(i + 1, k):
                    if adj[cur[i]][cur[j]]:
                        bits |= 1 << bit
                    bit += 1
            if best is None or bits < best:
                best = bits
            return
        for p in permutations(groups[gi]):
            gen(gi + 1, cur + list(p))

    gen(0, [])
    return (k, len(edges), best)


def main():
    t0 = time.time()
    bin_dir = ROOT / "code/bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    exe = bin_dir / "verify_components_alt"
    alt_tsv = bin_dir / "components_alt_697.tsv"

    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(ROOT / "code/verify_components_alt.cpp"), "-o", str(exe)],
        cwd=ROOT,
        check=True,
    )
    subprocess.run([str(exe), str(alt_tsv)], cwd=ROOT, check=True)

    alt_pairs = set()
    alt_graphs = set()
    with alt_tsv.open() as f:
        f.readline()
        for line in f:
            k, m, bits, cp = line.rstrip("\n").split("\t")
            g = (int(k), int(m), int(bits))
            alt_graphs.add(g)
            alt_pairs.add((g, cp))

    ref_pairs = set()
    ref_graphs = set()
    with (bin_dir / "components_all.tsv").open() as f:
        f.readline()
        for line in f:
            k, u, det5I, alpha, hd1, cp, entries = line.rstrip("\n").split("\t")
            k, u, det5I = int(k), int(u), int(det5I)
            if k >= 2 and u <= 14 and det5I * 1000 > 697 * (5 ** k):
                edges = []
                for tok in entries.split(";"):
                    i, j, _, _ = map(int, tok.split(":"))
                    edges.append((i, j))
                g = graph_canon_bits(k, edges)
                ref_graphs.add(g)
                ref_pairs.add((g, cp))

    assert alt_graphs == ref_graphs, f"Graph mismatch: {len(alt_graphs)} vs {len(ref_graphs)}"
    assert alt_pairs == ref_pairs, f"(Graph, charpoly) mismatch: {len(alt_pairs)} vs {len(ref_pairs)}"
    print(f"VERIFIED: Independent graph-first enumeration matches all {len(alt_graphs)} graphs and {len(alt_pairs)} (graph, charpoly) pairs in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
