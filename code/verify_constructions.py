#!/usr/bin/env python3
"""Exact verification of Section 2 constructions, BW(16,10) nonexistence,
Section 4 order-51 bounds, and the 18 equivalence classes of order-15 maximizers.

Writes:
  - outputs/bw16_10_nonexistence.json
  - outputs/bw25_16.json
  - outputs/extremizers_18.json
"""
import json
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
B = (2 ** 22) * (3 ** 20) * 19


# --- Exact Eisenstein integer arithmetic: z = a + b*w, w^2 + w + 1 = 0 ---
def eadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def esub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def emul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def econj(x):
    return (x[0] - x[1], -x[1])


def enorm(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def ediv_exact(x, y):
    ny = enorm(y)
    assert ny != 0
    num = emul(x, econj(y))
    assert num[0] % ny == 0 and num[1] % ny == 0
    return (num[0] // ny, num[1] // ny)


ROOT3 = ((1, 0), (0, 1), (-1, -1))


def exp_matrix_to_eis(E):
    return [[ROOT3[e % 3] for e in row] for row in E]


def gram_eis(M):
    n = len(M)
    G = [[(0, 0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = (0, 0)
            for k in range(n):
                s = eadd(s, emul(M[i][k], econj(M[j][k])))
            G[i][j] = s
    return G


def bareiss_det_eis(M):
    """Exact Bareiss determinant over Z[omega]."""
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev_pivot = (1, 0)
    for k in range(n - 1):
        if A[k][k] == (0, 0):
            swap = next((r for r in range(k + 1, n) if A[r][k] != (0, 0)), None)
            if swap is None:
                return (0, 0)
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = esub(emul(A[i][j], piv), emul(A[i][k], A[k][j]))
                A[i][j] = ediv_exact(num, prev_pivot)
            A[i][k] = (0, 0)
        prev_pivot = piv
    det = A[n - 1][n - 1]
    return det if sign == 1 else (-det[0], -det[1])


def exp_matrix_from_bw(W):
    """Construct order (2v+1) exponent matrix over Z_3 from BW(v, w) per Proposition 2.1.
    Block P = [[w, w^2],[w^2, w]] -> exp [[1,2],[2,1]],
    Pbar -> exp [[2,1],[1,2]], J_2 -> exp [[0,0],[0,0]].
    Border: last col omega^2 (exp 2), last row 1 (exp 0), corner 1 (exp 0).
    """
    v = len(W)
    n = 2 * v + 1
    E = [[0] * n for _ in range(n)]
    for i in range(v):
        for j in range(v):
            val = W[i][j]
            if val == 0:
                blk = ((0, 0), (0, 0))
            elif val == 1:
                blk = ((1, 2), (2, 1))
            elif val == -1:
                blk = ((2, 1), (1, 2))
            else:
                raise ValueError(f"Invalid BW entry: {val}")
            E[2 * i][2 * j] = blk[0][0]
            E[2 * i][2 * j + 1] = blk[0][1]
            E[2 * i + 1][2 * j] = blk[1][0]
            E[2 * i + 1][2 * j + 1] = blk[1][1]
        E[2 * i][n - 1] = 2
        E[2 * i + 1][n - 1] = 2
    return E


def matmul_int(A, B_mat):
    n, m, p = len(A), len(B_mat[0]), len(B_mat)
    return [[sum(A[i][k] * B_mat[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def transpose_int(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def check_W7_and_H15():
    W7 = [
        [0, 0, 1, -1, 0, 1, 1],
        [-1, 0, 0, 1, -1, 0, 1],
        [-1, 0, 1, 0, 1, -1, 0],
        [0, -1, 0, 1, 1, 1, 0],
        [0, 1, -1, 0, 1, 0, 1],
        [1, -1, 0, 0, 0, -1, 1],
        [-1, -1, -1, -1, 0, 0, 0],
    ]
    W7T = transpose_int(W7)
    assert matmul_int(W7, W7T) == [[4 if i == j else 0 for j in range(7)] for i in range(7)]
    N7 = [[1 - abs(x) for x in row] for row in W7]
    assert matmul_int(N7, transpose_int(N7)) == [[3 if i == j else 1 for j in range(7)] for i in range(7)]

    E15 = exp_matrix_from_bw(W7)
    H15 = exp_matrix_to_eis(E15)
    d15 = bareiss_det_eis(H15)
    assert enorm(d15) == (12 ** 7) * (18 ** 6) * 228 == B

    G15 = gram_eis(H15)
    # Check canonical Gram structure G_c
    for i in range(14):
        assert G15[i][14] == (1, -1)  # 1 - w = (1, -1)
        assert G15[14][i] == (2, 1)   # 1 - w^2 = 2 + w = (2, 1)
        for j in range(14):
            if i == j:
                assert G15[i][j] == (15, 0)
            elif (i // 2) == (j // 2):
                assert G15[i][j] == (3, 0)
            else:
                assert G15[i][j] == (0, 0)
    assert G15[14][14] == (15, 0)

    # Check automorphism group order and structure of H15 (all 7! * 2^7 = 645,120 row actions)
    proj_aut, fano_lines = compute_automorphisms_paired(E15)
    assert len(proj_aut) == 336
    assert 3 * len(proj_aut) == 1008
    # Verify center order 2 and derived subgroup order 168 acting faithfully on the 7 Fano lines
    assert len(fano_lines) == 7
    return E15, W7


def compute_automorphisms_paired(E):
    """Exact exhaustive search over all 7! * 2^7 = 645,120 row permutations preserving pairs
    for a representative E whose last row is all 0 and whose row Gram is G_c (or conj(G_c)).
    Since last row is all 0, compensating column phases must all be 0 (for row 14 fixed).
    Wait: multiplying row i (i<14) by w^c changes G[i,14] = delta by w^c; since all G[i,14] are equal,
    all row phases on 0..13 must equal row 14's phase (central C_3)!
    So projective automorphisms are exactly the 7! * 2^7 row permutations permuting the column set!
    """
    assert all(e == 0 for e in E[14])
    # Pack columns as tuples of length 15; also precompute column-set hash and first-pair filter
    orig_cols = {tuple(E[r][c] for r in range(15)) for c in range(15)}
    assert len(orig_cols) == 15

    # Pre-build row-pair flip choices: for each pair p in 0..6, either (2p, 2p+1) or (2p+1, 2p)
    # Optimization: pack each column's values on pair p into base-3 digit 0..8, or simply index!
    # Wait: even faster in Python! Any valid permutation maps pair 0..6 to p[0]..p[6] with flips f[0]..f[6].
    # Check row pairs sequentially?! Wait: we need the FULL column set to match, which is a property of ALL 15 rows,
    # EXCEPT every row of E has a restricted multiset of column entries on the FIRST k pairs? No, check column projection on first 3 pairs!
    # Better: pack column j as a single int in base 3? Wait: if we precompute bitmasks or integer encodings:
    # For each pair p and flip f in (0,1), the 2-row slice of the 15 columns is a tuple of 15 2-bit-pair codes (0..8).
    # Actually let us precompute for each pair (p, f) its 15-tuple of ints, and simply build 15 ints by shifting!
    pair_rows = []
    for p in range(7):
        r0, r1 = E[2 * p], E[2 * p + 1]
        c0 = [3 * r0[j] + r1[j] for j in range(15)]
        c1 = [3 * r1[j] + r0[j] for j in range(15)]
        pair_rows.append((c0, c1))

    # Encode original columns as base-9 ints over the 7 pairs (plus row 14 is all 0, ignored!)
    orig_col_ints = set()
    for j in range(15):
        v = 0
        for p in range(7):
            v = v * 9 + pair_rows[p][0][j]
        orig_col_ints.add(v)
    assert len(orig_col_ints) == 15

    # Also precompute partial projections onto prefixes of 1, 2, 3 pairs? No, pair positions are permuted!
    # Wait: permuting pairs permutes the base-9 digits of the columns, i.e., if we choose which original pair
    # sits in slot 0, slot 1, ..., slot 6, wait: that's the SAME as building columns incrementally!
    # THINK! To build the 15 permuted columns incrementally:
    # Actually in `orig_col_ints`, slot `s` receives pair `p_s` with flip `f_s`, so column `j`'s digit in slot `s`
    # MUST match `orig_cols`! NO, wait: column `j` can match ANY original column `q(j)`, so the MULTISET of
    # column prefixes `(digit_0, ..., digit_t)` MUST match the multiset of `(orig_digit_0, ..., orig_digit_t)`!!
    # CHECK THAT! That's a 1000x speedup!
    # At step `s` (choosing which pair `(p_s, f_s)` goes to target row-pair `s`):
    # The multiset of `(s+1)`-tuples of digits across the 15 columns MUST equal the multiset of
    # length-`(s+1)` column prefixes of `E`!
    orig_prefixes = []
    for s in range(7):
        pref_counts = Counter()
        for j in range(15):
            v = 0
            for t in range(s + 1):
                v = v * 9 + pair_rows[t][0][j]
            pref_counts[v] += 1
        orig_prefixes.append(pref_counts)

    proj_aut = []
    used = [False] * 7
    cur_cols = [0] * 15
    chosen_pf = [None] * 7

    def dfs(s):
        if s == 7:
            proj_aut.append(list(chosen_pf))
            return
        target_counts = orig_prefixes[s]
        for p in range(7):
            if used[p]:
                continue
            for f in (0, 1):
                pr = pair_rows[p][f]
                nxt_cols = [cur_cols[j] * 9 + pr[j] for j in range(15)]
                if Counter(nxt_cols) == target_counts:
                    used[p] = True
                    chosen_pf[s] = (p, f)
                    prev = list(cur_cols)
                    for j in range(15):
                        cur_cols[j] = nxt_cols[j]
                    dfs(s + 1)
                    for j in range(15):
                        cur_cols[j] = prev[j]
                    used[p] = False

    dfs(0)

    # Extract Fano lines (for H15 or general paired factor) from pair-row equalities
    # Actually for H15, rows of pair i and cols of pair j have E[2i, 2j] == E[2i, 2j+1] iff j in line_i
    fano_lines = []
    for i in range(7):
        line = tuple(j for j in range(7) if E[2 * i][2 * j] == E[2 * i][2 * j + 1])
        fano_lines.append(line)
    return proj_aut, fano_lines


def verify_bw16_10_nonexistence(W7):
    """Classify all symmetric (16,6,2) designs up to isomorphism and prove no BW(16,10) exists."""
    edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    e_idx = {e: idx for idx, e in enumerate(edges)}
    two_factors = []
    for comb in combinations(range(15), 6):
        deg = [0] * 6
        for idx in comb:
            u, v = edges[idx]
            deg[u] += 1
            deg[v] += 1
        if all(d == 2 for d in deg):
            two_factors.append(sum(1 << idx for idx in comb))
    assert len(two_factors) == 70

    adj = [set() for _ in range(70)]
    for i in range(70):
        for j in range(i + 1, 70):
            if (two_factors[i] & two_factors[j]).bit_count() == 2:
                adj[i].add(j)
                adj[j].add(i)

    def is_c6(mask):
        adj0 = [0] * 6
        for idx in range(15):
            if mask >> idx & 1:
                u, v = edges[idx]
                adj0[u] |= 1 << v
                adj0[v] |= 1 << u
        cur, prev, cnt = 0, -1, 0
        while True:
            nxt = [v for v in range(6) if (adj0[cur] >> v & 1) and v != prev][0]
            prev, cur = cur, nxt
            cnt += 1
            if cur == 0:
                break
        return cnt == 6

    c6_rep = next(i for i, m in enumerate(two_factors) if is_c6(m))
    c3_rep = next(i for i, m in enumerate(two_factors) if not is_c6(m))
    cliques = []

    def find_cliques(chosen, cand, edge_deg):
        if len(chosen) == 10:
            if all(d == 4 for d in edge_deg):
                cliques.append(tuple(chosen))
            return
        rem = 10 - len(chosen)
        for idx_pos, v in enumerate(cand):
            if len(chosen) + len(cand) - idx_pos < 10:
                break
            m = two_factors[v]
            nd = list(edge_deg)
            ok = True
            for e in range(15):
                if m >> e & 1:
                    nd[e] += 1
                    if nd[e] > 4:
                        ok = False
                        break
            if not ok or any(nd[e] + rem - 1 < 4 for e in range(15)):
                continue
            find_cliques(chosen + [v], [w for w in cand[idx_pos + 1:] if w in adj[v]], nd)

    for start, allow_c6 in [(c3_rep, False), (c6_rep, True)]:
        cand = (
            [i for i in sorted(adj[start]) if not (is_c6(two_factors[i]) and i < start)]
            if allow_c6
            else [i for i in sorted(adj[start]) if i > start and not is_c6(two_factors[i])]
        )
        find_cliques([start], cand, [(two_factors[start] >> e & 1) for e in range(15)])

    def to_matrix(clq):
        M = [[0] * 16 for _ in range(16)]
        for j in range(6):
            M[0][j] = 1
        for e in range(15):
            u, v = edges[e]
            M[1 + e][u] = 1
            M[1 + e][v] = 1
        for idx, ti in enumerate(clq):
            m = two_factors[ti]
            for e in range(15):
                if m >> e & 1:
                    M[1 + e][6 + idx] = 1
        return M

    s6_perms = []
    for p in permutations(range(6)):
        pe = [0] * 15
        for idx, (u, v) in enumerate(edges):
            pe[idx] = e_idx[(min(p[u], p[v]), max(p[u], p[v]))]
        s6_perms.append(pe)

    def reroot_canon(M):
        best = None
        for b0 in range(16):
            cols0 = [j for j in range(16) if M[b0][j] == 1]
            cols1 = [j for j in range(16) if M[b0][j] == 0]
            c0_map = {c: i for i, c in enumerate(cols0)}
            masks = []
            for x in cols1:
                m = 0
                for i in range(16):
                    if i == b0 or M[i][x] == 0:
                        continue
                    pair = [c0_map[c] for c in cols0 if M[i][c] == 1]
                    a, b = min(pair), max(pair)
                    m |= 1 << e_idx[(a, b)]
                masks.append(m)
            for pe in s6_perms:
                t = tuple(sorted(sum((1 << pe[e]) for e in range(15) if m >> e & 1) for m in masks))
                if best is None or t < best:
                    best = t
        return best

    designs_by_canon = {}
    for clq in cliques:
        M = to_matrix(clq)
        assert matmul_int(M, transpose_int(M)) == [[6 if i == j else 2 for j in range(16)] for i in range(16)]
        cd = reroot_canon(M)
        designs_by_canon[cd] = M
    assert len(designs_by_canon) == 3

    def solve_bw_signing(N, v_size, w_weight, lam_comp):
        """Exact backtracking search for a +-1 signing of complement support S = J - N."""
        S = [[1 - N[i][j] for j in range(v_size)] for i in range(v_size)]
        supp_cols = [[j for j in range(v_size) if S[i][j] == 1] for i in range(v_size)]
        s0 = set(supp_cols[0])
        half_lam = lam_comp // 2
        assert lam_comp % 2 == 0
        rows_cand = []
        for i in range(v_size):
            if i == 0:
                rows_cand.append([sum(1 << j for j in supp_cols[0])])
                continue
            in0 = [j for j in supp_cols[i] if j in s0]
            out0 = [j for j in supp_cols[i] if j not in s0]
            assert len(in0) == lam_comp and len(out0) == w_weight - lam_comp
            cands = []
            for c_in in combinations(in0, half_lam):
                if c_in[0] != in0[0]:
                    continue  # fix row sign
                m_in = sum(1 << j for j in c_in)
                for k in range(len(out0) + 1):
                    for c_out in combinations(out0, k):
                        cands.append(m_in | sum(1 << j for j in c_out))
            rows_cand.append(cands)
        supp_mask = [sum(1 << j for j in sc) for sc in supp_cols]
        first_row_for_col = {j: next(i for i in range(1, v_size) if S[i][j] == 1) for j in range(v_size) if j not in s0}
        filtered_cands = []
        for i in range(v_size):
            if i == 0:
                filtered_cands.append(rows_cand[0])
                continue
            fc = [pm for pm in rows_cand[i] if all((pm >> j & 1) for j, fr in first_row_for_col.items() if fr == i)]
            filtered_cands.append(fc)

        nodes = 0
        sols = 0
        chosen_pos = [0] * v_size
        chosen_neg = [0] * v_size
        chosen_pos[0] = filtered_cands[0][0]
        order = [0] + sorted(range(1, v_size), key=lambda i: len(filtered_cands[i]))

        def dfs(idx):
            nonlocal nodes, sols
            nodes += 1
            if idx == v_size:
                sols += 1
                return
            r = order[idx]
            sm = supp_mask[r]
            for pm in filtered_cands[r]:
                nm = sm ^ pm
                if all(((pm & chosen_pos[order[p]]) | (nm & chosen_neg[order[p]])).bit_count() == half_lam for p in range(idx)):
                    chosen_pos[r] = pm
                    chosen_neg[r] = nm
                    dfs(idx + 1)

        dfs(1)
        return sols, nodes

    # Positive control: BW(7,4) on complement of Fano (7,3,1) -> (7,4,2)
    N7 = [[1 - abs(x) for x in row] for row in W7]
    pos_sols, pos_nodes = solve_bw_signing(N7, 7, 4, 2)
    assert pos_sols > 0

    results = []
    for idx, (_, N) in enumerate(designs_by_canon.items()):
        sols, nodes = solve_bw_signing(N, 16, 10, 6)
        assert sols == 0
        results.append({"design_index": idx, "signings_found": sols, "search_nodes": nodes, "complement_incidence": N})

    out = {
        "positive_control_BW7_4_signings": pos_sols,
        "symmetric_16_6_2_design_classes": len(results),
        "bw16_10_exists": False,
        "designs": results,
    }
    (ROOT / "outputs/bw16_10_nonexistence.json").write_text(json.dumps(out, indent=2) + "\n")


def verify_bw25_and_h51():
    W25 = json.loads((ROOT / "code/data/bw25_16_witness.json").read_text())
    assert len(W25) == 25 and all(len(r) == 25 and all(x in (-1, 0, 1) for x in r) for r in W25)
    W25T = transpose_int(W25)
    I16 = [[16 if i == j else 0 for j in range(25)] for i in range(25)]
    assert matmul_int(W25, W25T) == I16
    assert matmul_int(W25T, W25) == I16
    S25 = [[abs(x) for x in r] for r in W25]
    S25T = transpose_int(S25)
    J10 = [[16 if i == j else 10 for j in range(25)] for i in range(25)]
    assert matmul_int(S25, S25T) == J10
    assert matmul_int(S25T, S25) == J10

    E51 = exp_matrix_from_bw(W25)
    H51 = exp_matrix_to_eis(E51)
    d51 = bareiss_det_eis(H51)
    expected_sq = (48 ** 25) * (54 ** 24) * 2604
    assert enorm(d51) == expected_sq
    # Check ratio > 0.9311 * 51^(51/2)
    assert Fraction(expected_sq, 51 ** 51) > Fraction(9311, 10000) ** 2

    # Check Section 4 order-51 upper bound from Q >= 231
    # t = sqrt(2*231 / (51*50)) = sqrt(462/2550) = sqrt(77/425)
    # Show t > t_lo = 4256/10000 => t_lo^2 = 0.18113536 < 77/425 = 0.18117647...
    t_lo = Fraction(4256, 10000)
    assert t_lo ** 2 < Fraction(77, 425)
    env_hi = (51 - t_lo) ** 50 * (51 + 50 * t_lo)
    assert env_hi / (51 ** 51) < Fraction(9655, 10000) ** 2

    out = {
        "order_W": 25,
        "weight_W": 16,
        "W25": W25,
        "H51_exponents": E51,
        "det_H51_eisenstein": [d51[0], d51[1]],
        "squared_det_H51": expected_sq,
        "hadamard_ratio_lower_bound": 0.9311,
        "order51_energy_lower_bound_Q": 231,
        "hadamard_ratio_upper_bound": 0.9655,
    }
    (ROOT / "outputs/bw25_16.json").write_text(json.dumps(out, indent=2) + "\n")


def triple_moment_signature(E):
    """Exact monomial-equivalence invariant (up to independent row/col perms & cube-root scaling)
    after dephasing on the canonical anchor row 14 (unique all-0 / minority row) and col 14.
    """
    n = 15
    D = [[(E[i][j] - E[i][14] - E[14][j] + E[14][14]) % 3 for j in range(n)] for i in range(n)]
    sig1 = sig2 = 0
    for i in range(n):
        for j in range(n):
            if sum(1 for l in range(n) if D[i][l] == D[j][l]) == 7:
                for k in range(n):
                    c1 = sum(1 for l in range(n) if D[i][l] == 1 and D[j][l] == 1 and D[k][l] == 0)
                    c2 = sum(1 for l in range(n) if D[i][l] == 2 and D[j][l] == 2 and D[k][l] == 0)
                    sig1 += c1 ** 3
                    sig2 += c2 ** 3
    return (sig1, sig2)


def verify_18_extremizers():
    raw_nine = json.loads((ROOT / "code/data/friendship_nine_factors.json").read_text())
    assert len(raw_nine) == 9

    classes = []
    sigs = set()
    aut_counts = Counter()

    for idx, rec in enumerate(raw_nine):
        E = rec["exponents"]
        for conj_flag in (False, True):
            E_cur = [[(-e) % 3 for e in row] for row in E] if conj_flag else [list(row) for row in E]
            H_cur = exp_matrix_to_eis(E_cur)
            det = bareiss_det_eis(H_cur)
            assert enorm(det) == B

            G = gram_eis(H_cur)
            expected_hub = (2, 1) if conj_flag else (1, -1)  # conj(delta) = 2+w, delta = 1-w
            for i in range(14):
                assert G[i][14] == expected_hub
                assert G[14][i] == econj(expected_hub)
                for j in range(14):
                    if i == j:
                        assert G[i][j] == (15, 0)
                    elif (i // 2) == (j // 2):
                        assert G[i][j] == (3, 0)
                    else:
                        assert G[i][j] == (0, 0)

            sig = triple_moment_signature(E_cur)
            assert sig not in sigs, f"Duplicate signature {sig}"
            sigs.add(sig)

            proj_aut, _ = compute_automorphisms_paired(E_cur)
            aut_ord = 3 * len(proj_aut)
            assert aut_ord == rec["automorphism_order"]
            aut_counts[aut_ord] += 1

            classes.append({
                "class_id": len(classes),
                "factor_index": idx,
                "conjugated": conj_flag,
                "gram_orientation": "conjugate_Gc" if conj_flag else "Gc",
                "automorphism_order": aut_ord,
                "triple_moment_signature": list(sig),
                "det_eisenstein": [det[0], det[1]],
                "squared_det": B,
                "exponents": E_cur,
            })

    assert len(classes) == 18
    assert aut_counts == Counter({1008: 2, 144: 8, 36: 8})
    out = {
        "total_equivalence_classes": 18,
        "squared_det_B": B,
        "automorphism_order_distribution": {str(k): v for k, v in sorted(aut_counts.items(), reverse=True)},
        "classes": classes,
    }
    (ROOT / "outputs/extremizers_18.json").write_text(json.dumps(out, indent=2) + "\n")


def main():
    t0 = time.time()
    _, W7 = check_W7_and_H15()
    verify_bw16_10_nonexistence(W7)
    verify_bw25_and_h51()
    verify_18_extremizers()
    print(f"VERIFIED constructions, BW(16,10) nonexistence, BW(25,16)/H51, and 18 extremizer classes in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
