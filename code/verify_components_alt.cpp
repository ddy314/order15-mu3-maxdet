// Independent graph-first enumerator for Section 3.5 (rho_D > 0.697, u_D <= 14).
// Generates unweighted connected simple graphs inductively from K_1 up to v=10
// with m <= 14 (sound by Lemma 3.3), assigns spanning-tree orbit representatives
// and chord phases vertex-by-vertex with Fischer prefix pruning (rho_prefix > 0.697),
// and outputs all achievable (canonical_graph, charpoly(T_D)) pairs.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using i128 = __int128_t;

struct Eis {
    int64_t a = 0, b = 0;
    bool operator==(const Eis& o) const { return a == o.a && b == o.b; }
    bool operator<(const Eis& o) const { return a != o.a ? a < o.a : b < o.b; }
};
inline Eis econj(const Eis& x) { return {x.a - x.b, -x.b}; }
inline Eis emul(const Eis& x, const Eis& y) {
    return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b};
}
inline int64_t enorm(const Eis& x) { return x.a * x.a - x.a * x.b + x.b * x.b; }

struct Eis128 { i128 a = 0, b = 0; };
inline Eis128 operator+(const Eis128& x, const Eis128& y) { return {x.a + y.a, x.b + y.b}; }
inline Eis128 operator*(const Eis128& x, const Eis128& y) {
    return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b};
}

static const array<Eis, 6> UNITS = {{{1,0},{0,1},{-1,-1},{-1,0},{0,-1},{1,1}}};

// Canonicalize unweighted simple graph on k<=10 vertices into (k, m, bitmask of upper triangle)
using GraphKey = tuple<int, int, uint64_t>;

static GraphKey canon_graph(int k, const vector<pair<int,int>>& edges) {
    int adj[10][10] = {};
    int deg[10] = {};
    for (auto [u, v] : edges) {
        adj[u][v] = adj[v][u] = 1;
        deg[u]++; deg[v]++;
    }
    using VType = pair<int, vector<int>>;
    map<VType, vector<int>> buckets;
    for (int i = 0; i < k; ++i) {
        vector<int> nd;
        for (int j = 0; j < k; ++j) if (adj[i][j]) nd.push_back(deg[j]);
        sort(nd.begin(), nd.end());
        buckets[{deg[i], nd}].push_back(i);
    }
    vector<vector<int>> groups;
    for (auto& kv : buckets) groups.push_back(kv.second);

    uint64_t best = ~0ULL;
    vector<int> p(k);
    auto gen = [&](auto& self, int gi, int pos) -> void {
        if (gi == (int)groups.size()) {
            uint64_t bits = 0;
            int bit = 0;
            for (int i = 0; i < k; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    if (adj[p[i]][p[j]]) bits |= (1ULL << bit);
                    bit++;
                }
            }
            if (bits < best) best = bits;
            return;
        }
        auto g = groups[gi];
        sort(g.begin(), g.end());
        do {
            for (size_t t = 0; t < g.size(); ++t) p[pos + t] = g[t];
            self(self, gi + 1, pos + (int)g.size());
        } while (next_permutation(g.begin(), g.end()));
    };
    gen(gen, 0, 0);
    return {k, (int)edges.size(), best};
}

static void det_adj_5I(int k, const Eis mat[10][10], i128& det_out, Eis128 adj_out[10][10]) {
    Eis128 A[10][10], M[10][10], TM[10][10];
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            A[i][j] = (i == j) ? Eis128{5, 0} : Eis128{mat[i][j].a, mat[i][j].b};
            M[i][j] = (i == j) ? Eis128{1, 0} : Eis128{0, 0};
        }
    }
    for (int step = 1; step <= k; ++step) {
        if (step == k) {
            i128 sign = ((k - 1) % 2 == 0) ? 1 : -1;
            for (int i = 0; i < k; ++i)
                for (int j = 0; j < k; ++j)
                    adj_out[i][j] = {sign * M[i][j].a, sign * M[i][j].b};
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                Eis128 s{0, 0};
                for (int l = 0; l < k; ++l) {
                    if ((A[i][l].a || A[i][l].b) && (M[l][j].a || M[l][j].b))
                        s = s + A[i][l] * M[l][j];
                }
                TM[i][j] = s;
            }
        }
        i128 tra = 0, trb = 0;
        for (int i = 0; i < k; ++i) { tra += TM[i][i].a; trb += TM[i][i].b; }
        if (trb != 0 || tra % step != 0) throw runtime_error("Faddeev error");
        i128 c = -(tra / step);
        if (step == k) {
            det_out = (k % 2 == 0) ? c : -c;
            return;
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) M[i][j] = TM[i][j];
            M[i][i].a += c;
        }
    }
}

static string charpoly_T(int k, const Eis mat[10][10]) {
    Eis128 M[10][10], TM[10][10];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            M[i][j] = (i == j) ? Eis128{1, 0} : Eis128{0, 0};
    ostringstream oss;
    for (int step = 1; step <= k; ++step) {
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                Eis128 s{0, 0};
                for (int l = 0; l < k; ++l) {
                    if ((mat[i][l].a || mat[i][l].b) && (M[l][j].a || M[l][j].b))
                        s = s + Eis128{mat[i][l].a, mat[i][l].b} * M[l][j];
                }
                TM[i][j] = s;
            }
        }
        i128 tra = 0, trb = 0;
        for (int i = 0; i < k; ++i) { tra += TM[i][i].a; trb += TM[i][i].b; }
        if (trb != 0 || tra % step != 0) throw runtime_error("Faddeev T error");
        i128 c = -(tra / step);
        if (step > 1) oss << ",";
        oss << static_cast<long long>(c);
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) M[i][j] = TM[i][j];
            M[i][i].a += c;
        }
    }
    return oss.str();
}

int main(int argc, char** argv) {
    if (argc != 2) throw runtime_error("output tsv path required");
    auto t0 = chrono::steady_clock::now();

    // 1. Build L U -L and entries with norm <= 7
    set<Eis> L_set;
    for (int n0 = 0; n0 <= 15; ++n0) {
        for (int n1 = 0; n1 <= 15 - n0; ++n1) {
            int n2 = 15 - n0 - n1;
            int a = n0 - n2, b = n1 - n2;
            if (a % 3 == 0 && b % 3 == 0 && (a || b)) L_set.insert({a / 3, b / 3});
        }
    }
    set<Eis> Lm = L_set;
    for (auto& z : L_set) Lm.insert({-z.a, -z.b});
    vector<Eis> nz;
    for (auto& z : Lm) if (enorm(z) <= 7) nz.push_back(z);
    sort(nz.begin(), nz.end(), [](const Eis& x, const Eis& y) {
        return enorm(x) != enorm(y) ? enorm(x) < enorm(y) : x < y;
    });
    map<int64_t, vector<Eis>> orbits;
    set<Eis> seen;
    for (auto& z : nz) {
        if (seen.count(z)) continue;
        orbits[enorm(z)].push_back(z);
        for (auto& u : UNITS) seen.insert(emul(z, u));
    }

    i128 pow5[12];
    pow5[0] = 1;
    for (int i = 1; i < 12; ++i) pow5[i] = pow5[i - 1] * 5;

    // Inductive graph-first search
    map<GraphKey, vector<pair<int,int>>> level_prev;
    level_prev[{1, 0, 0ULL}] = {};

    ofstream out(argv[1]);
    out << "k\tm\tgraph_bits\tcharpoly\n";

    size_t total_graphs = 0, total_pairs = 0;
    uint64_t total_states = 0;

    for (int v = 2; v <= 10; ++v) {
        map<GraphKey, vector<pair<int,int>>> cand_graphs;
        for (auto& kv : level_prev) {
            const auto& prev_edges = kv.second;
            int m_prev = prev_edges.size();
            if (m_prev >= 14) continue;
            int max_deg = min(v - 1, 14 - m_prev);
            for (int mask = 1; mask < (1 << (v - 1)); ++mask) {
                if (__builtin_popcount(mask) > max_deg) continue;
                auto new_edges = prev_edges;
                for (int u = 0; u < v - 1; ++u) {
                    if (mask >> u & 1) new_edges.push_back({u, v - 1});
                }
                GraphKey gk = canon_graph(v, new_edges);
                if (!cand_graphs.count(gk)) cand_graphs[gk] = move(new_edges);
            }
        }

        map<GraphKey, vector<pair<int,int>>> level_surv;
        for (auto& kv : cand_graphs) {
            const GraphKey& gk = kv.first;
            const auto& edges = kv.second;
            int m = edges.size();

            // Greedy vertex order for dense prefix Fischer pruning
            int adj_m[10] = {};
            for (auto [a, b] : edges) { adj_m[a] |= 1 << b; adj_m[b] |= 1 << a; }
            int start = 0;
            for (int i = 1; i < v; ++i)
                if (__builtin_popcount(adj_m[i]) > __builtin_popcount(adj_m[start])) start = i;
            vector<int> order = {start};
            int chosen_mask = 1 << start;
            while ((int)order.size() < v) {
                int best_u = -1, best_sc = -1, best_deg = -1;
                for (int u = 0; u < v; ++u) {
                    if (chosen_mask >> u & 1) continue;
                    int sc = __builtin_popcount(adj_m[u] & chosen_mask);
                    int dg = __builtin_popcount(adj_m[u]);
                    if (sc > best_sc || (sc == best_sc && dg > best_deg)) {
                        best_sc = sc; best_deg = dg; best_u = u;
                    }
                }
                order.push_back(best_u);
                chosen_mask |= 1 << best_u;
            }
            int inv[10];
            for (int i = 0; i < v; ++i) inv[order[i]] = i;
            vector<vector<int>> back_nbrs(v);
            for (auto [a, b] : edges) {
                int ia = inv[a], ib = inv[b];
                if (ia < ib) back_nbrs[ib].push_back(ia);
                else back_nbrs[ia].push_back(ib);
            }
            for (int r = 1; r < v; ++r) sort(back_nbrs[r].begin(), back_nbrs[r].end());
            int rem_after[10] = {};
            int cur_rem = m;
            for (int r = 0; r < v; ++r) {
                cur_rem -= back_nbrs[r].size();
                rem_after[r] = cur_rem;
            }

            Eis mat[10][10] = {};
            set<string> found_cps;
            Eis128 init_adj[10][10] = {};
            init_adj[0][0] = {1, 0};

            auto dfs_vertex = [&](auto& self_v, int r, int used_u, i128 det_prev, const Eis128 adj_prev[10][10]) -> void {
                if (r == v) {
                    found_cps.insert(charpoly_T(v, mat));
                    return;
                }
                const auto& nbrs = back_nbrs[r];
                int deg_r = nbrs.size();
                int budget_r = 14 - used_u - rem_after[r];
                i128 thresh = 697 * pow5[r + 1];
                int L_prev = 0;
                while (L_prev * L_prev < 2 * used_u) L_prev++;
                i128 rhs_schur = (i128)(5 + L_prev) * (5000 * det_prev - thresh);
                if (rhs_schur <= 0) return;
                int max_schur = static_cast<int>((rhs_schur - 1) / (1000 * det_prev));
                if (max_schur < deg_r) return;
                if (max_schur < budget_r) budget_r = max_schur;

                auto dfs_edge = [&](auto& self_e, int e_idx, int cur_u) -> void {
                    if (e_idx == deg_r) {
                        total_states++;
                        i128 quad_a = 0;
                        for (int ii : nbrs) {
                            Eis c_i = econj(mat[ii][r]);
                            Eis128 rs{0, 0};
                            for (int jj : nbrs) {
                                rs = rs + adj_prev[ii][jj] * Eis128{mat[jj][r].a, mat[jj][r].b};
                            }
                            quad_a += (i128)c_i.a * rs.a - (i128)c_i.b * rs.b;
                        }
                        i128 det_p = 5 * det_prev - quad_a;
                        if (det_p * 1000 <= thresh) return;
                        if (r + 1 == v) {
                            self_v(self_v, v, used_u + cur_u, det_p, adj_prev);
                        } else {
                            i128 dchk;
                            Eis128 adj_nxt[10][10];
                            det_adj_5I(r + 1, mat, dchk, adj_nxt);
                            if (dchk != det_p) throw runtime_error("Schur mismatch");
                            self_v(self_v, r + 1, used_u + cur_u, det_p, adj_nxt);
                        }
                        return;
                    }
                    int uv = nbrs[e_idx];
                    int max_w = budget_r - cur_u - (deg_r - 1 - e_idx);
                    if (max_w < 1) return;
                    if (e_idx == 0) {
                        for (int w : {1, 3, 4, 7}) {
                            if (w > max_w) break;
                            for (const Eis& val : orbits[w]) {
                                mat[uv][r] = val;
                                mat[r][uv] = econj(val);
                                self_e(self_e, e_idx + 1, cur_u + w);
                            }
                        }
                    } else {
                        for (const Eis& val : nz) {
                            int w = static_cast<int>(enorm(val));
                            if (w > max_w) break;
                            mat[uv][r] = val;
                            mat[r][uv] = econj(val);
                            self_e(self_e, e_idx + 1, cur_u + w);
                        }
                    }
                    mat[uv][r] = {0, 0};
                    mat[r][uv] = {0, 0};
                };
                dfs_edge(dfs_edge, 0, 0);
            };
            dfs_vertex(dfs_vertex, 1, 0, 5, init_adj);

            if (!found_cps.empty()) {
                level_surv[gk] = edges;
                total_graphs++;
                for (const string& cp : found_cps) {
                    total_pairs++;
                    out << get<0>(gk) << "\t" << get<1>(gk) << "\t" << get<2>(gk) << "\t" << cp << "\n";
                }
            }
        }
        cout << "v=" << v << ": candidate_graphs=" << cand_graphs.size()
             << ", surviving_graphs=" << level_surv.size() << ", total_states=" << total_states << endl;
        if (level_surv.empty()) break;
        level_prev = move(level_surv);
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Graph-first enumeration complete: " << total_graphs << " graphs, "
         << total_pairs << " (graph, charpoly) pairs in " << dt << "s." << endl;
    return 0;
}
