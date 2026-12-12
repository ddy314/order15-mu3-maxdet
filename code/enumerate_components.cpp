// Exact vertex-by-vertex enumeration of Section 3.4 component classes.
// Enumerates all connected Hermitian matrices T_D over {0} U L U -L
// satisfying rho_D = det(I + T_D/5) >= B / 15^15 and u_D <= 18,
// up to simultaneous row/column permutation and diagonal switching by +-mu_3.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

using i128 = __int128_t;

// Exact Eisenstein integer a + b*omega, omega^2 + omega + 1 = 0.
struct Eis {
    int64_t a = 0;
    int64_t b = 0;
    bool operator==(const Eis& o) const { return a == o.a && b == o.b; }
    bool operator!=(const Eis& o) const { return !(*this == o); }
    bool operator<(const Eis& o) const { return a != o.a ? a < o.a : b < o.b; }
};

inline Eis operator+(const Eis& x, const Eis& y) { return {x.a + y.a, x.b + y.b}; }
inline Eis operator-(const Eis& x, const Eis& y) { return {x.a - y.a, x.b - y.b}; }
inline Eis operator-(const Eis& x) { return {-x.a, -x.b}; }
inline Eis conj(const Eis& x) { return {x.a - x.b, -x.b}; }
inline Eis operator*(const Eis& x, const Eis& y) {
    return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b};
}
inline int64_t norm(const Eis& x) { return x.a * x.a - x.a * x.b + x.b * x.b; }

struct Eis128 {
    i128 a = 0;
    i128 b = 0;
};
inline Eis128 operator+(const Eis128& x, const Eis128& y) { return {x.a + y.a, x.b + y.b}; }
inline Eis128 operator-(const Eis128& x, const Eis128& y) { return {x.a - y.a, x.b - y.b}; }
inline Eis128 operator*(const Eis128& x, const Eis128& y) {
    return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b};
}

static const array<Eis, 6> UNITS = {{
    {1, 0}, {0, 1}, {-1, -1}, {-1, 0}, {0, -1}, {1, 1}
}};

// 5^15 = 30517578125
// B / 15^15 = (2^22 * 3^20 * 19) / (3^15 * 5^15) = (2^22 * 3^5 * 19) / 5^15
static constexpr i128 B_RED_NUM = (i128(1) << 22) * 243 * 19; // 19365101568
static constexpr i128 POW5_15 = 30517578125LL;

static i128 pow5(int k) {
    i128 r = 1;
    for (int i = 0; i < k; ++i) r *= 5;
    return r;
}

static bool passes_det_threshold(int k, i128 det5I) {
    if (det5I <= 0) return false;
    if (k <= 15) {
        return det5I * pow5(15 - k) >= B_RED_NUM;
    }
    return det5I >= B_RED_NUM * pow5(k - 15);
}

struct Comp {
    int k = 0;
    int u = 0;
    vector<Eis> mat;        // k x k row-major matrix T_D
    vector<int64_t> charpoly; // monic degree k: c_0..c_{k-1} where x^k + c_0 x^{k-1} + ... + c_{k-1}
    i128 det5I = 0;         // det(5I + T_D)
    vector<Eis128> adj5I;   // adj(5I + T_D), k x k
    vector<int> norm_deg_sig; // sorted vertex weight-sums (or sorted incident edge norms)
    int alpha = 0;
    bool has_deg1 = false;
};

// Compute charpoly of T_D and det/adj of 5I + T_D using Faddeev-LeVerrier.
static void compute_spectral(Comp& C) {
    int k = C.k;
    C.charpoly.assign(k, 0);
    // 1. Charpoly of T_D
    vector<Eis128> M(k * k, {0, 0});
    for (int i = 0; i < k; ++i) M[i * k + i] = {1, 0};
    vector<Eis128> T(k * k);
    for (int i = 0; i < k * k; ++i) T[i] = {C.mat[i].a, C.mat[i].b};

    vector<Eis128> TM(k * k);
    for (int step = 1; step <= k; ++step) {
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                Eis128 s{0, 0};
                for (int l = 0; l < k; ++l) {
                    s = s + T[i * k + l] * M[l * k + j];
                }
                TM[i * k + j] = s;
            }
        }
        Eis128 tr{0, 0};
        for (int i = 0; i < k; ++i) tr = tr + TM[i * k + i];
        if (tr.b != 0 || tr.a % step != 0) {
            throw runtime_error("Non-integer trace in Faddeev-LeVerrier for T_D");
        }
        i128 c = -(tr.a / step);
        C.charpoly[step - 1] = static_cast<int64_t>(c);
        for (int i = 0; i < k * k; ++i) M[i] = TM[i];
        for (int i = 0; i < k; ++i) M[i * k + i].a += c;
    }
    for (int i = 0; i < k * k; ++i) {
        if (M[i].a != 0 || M[i].b != 0) throw runtime_error("Cayley-Hamilton failed for T_D");
    }

    // 2. det(5I + T_D) and adj(5I + T_D) directly from A = 5I + T_D
    vector<Eis128> A = T;
    for (int i = 0; i < k; ++i) A[i * k + i].a += 5;
    fill(M.begin(), M.end(), Eis128{0, 0});
    for (int i = 0; i < k; ++i) M[i * k + i] = {1, 0};
    C.adj5I.assign(k * k, {0, 0});

    for (int step = 1; step <= k; ++step) {
        if (step == k) {
            i128 sign = ((k - 1) % 2 == 0) ? 1 : -1;
            for (int i = 0; i < k * k; ++i) {
                C.adj5I[i] = {sign * M[i].a, sign * M[i].b};
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                Eis128 s{0, 0};
                for (int l = 0; l < k; ++l) {
                    s = s + A[i * k + l] * M[l * k + j];
                }
                TM[i * k + j] = s;
            }
        }
        Eis128 tr{0, 0};
        for (int i = 0; i < k; ++i) tr = tr + TM[i * k + i];
        if (tr.b != 0 || tr.a % step != 0) {
            throw runtime_error("Non-integer trace in Faddeev-LeVerrier for 5I+T_D");
        }
        i128 c = -(tr.a / step);
        if (step == k) {
            C.det5I = (k % 2 == 0) ? c : -c;
        }
        for (int i = 0; i < k * k; ++i) M[i] = TM[i];
        for (int i = 0; i < k; ++i) M[i * k + i].a += c;
    }

    // 3. Sorted vertex incident norm signatures (invariant under perm & unit switching)
    // Encode sorted edge norms incident to each vertex uniquely into an integer hash/list
    vector<vector<int>> vnorms(k);
    C.has_deg1 = false;
    vector<int> adj_mask(k, 0);
    for (int i = 0; i < k; ++i) {
        int deg = 0;
        for (int j = 0; j < k; ++j) {
            if (i != j && (C.mat[i * k + j].a != 0 || C.mat[i * k + j].b != 0)) {
                vnorms[i].push_back(static_cast<int>(norm(C.mat[i * k + j])));
                adj_mask[i] |= (1 << j);
                deg++;
            }
        }
        if (deg == 1) C.has_deg1 = true;
        sort(vnorms[i].begin(), vnorms[i].end());
    }
    C.norm_deg_sig.resize(k);
    for (int i = 0; i < k; ++i) {
        // pack sorted norms into a 64-bit-safe int (Wait: norms <= 9, at most 11 neighbors, base 10!)
        // Wait: better use polynomial hash or simple sum + max + deg? Let's keep exact small tuple hash!
        uint64_t h = vnorms[i].size();
        for (int nm : vnorms[i]) h = h * 31ULL + static_cast<uint64_t>(nm);
        C.norm_deg_sig[i] = static_cast<int>(h & 0x7fffffff);
    }
    sort(C.norm_deg_sig.begin(), C.norm_deg_sig.end());

    // 4. Independence number alpha(G)
    int best_indep = 1;
    auto dfs_indep = [&](auto& self, int idx, int avail, int sz) -> void {
        if (sz + __builtin_popcount(avail) <= best_indep) return;
        if (avail == 0) {
            best_indep = max(best_indep, sz);
            return;
        }
        int v = __builtin_ctz(avail);
        int rest = avail ^ (1 << v);
        self(self, v + 1, rest & ~adj_mask[v], sz + 1);
        self(self, v + 1, rest, sz);
    };
    dfs_indep(dfs_indep, 0, (1 << k) - 1, 0);
    C.alpha = best_indep;
}

// Fast exact equivalence test: exists perm pi and diagonal u in (+-mu_3)^k s.t.
// B[i, j] = conj(u[i]) * A[pi(i), pi(j)] * u[j]
// Uses BFS order on B so u[i] is uniquely determined along tree edges!
static bool is_equivalent(const Comp& A, const Comp& B) {
    int k = A.k;
    if (k != B.k || A.u != B.u || A.charpoly != B.charpoly || A.norm_deg_sig != B.norm_deg_sig)
        return false;
    if (k <= 1) return true;

    // Build vertex norm multisets for exact pre-filtering
    auto get_vnorms = [&](const Comp& C) {
        vector<vector<int>> vn(k);
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                if (i != j && (C.mat[i * k + j].a != 0 || C.mat[i * k + j].b != 0))
                    vn[i].push_back(static_cast<int>(norm(C.mat[i * k + j])));
            }
            sort(vn[i].begin(), vn[i].end());
        }
        return vn;
    };
    auto vnA = get_vnorms(A);
    auto vnB = get_vnorms(B);

    // BFS ordering of B starting from a vertex with smallest/rarest degree multiset
    int rootB = 0;
    for (int i = 1; i < k; ++i) {
        if (vnB[i].size() > vnB[rootB].size()) rootB = i; // high degree first prunes quickly
    }
    vector<int> order;
    vector<int> parent(k, -1);
    vector<bool> vis(k, false);
    order.push_back(rootB);
    vis[rootB] = true;
    for (size_t idx = 0; idx < order.size(); ++idx) {
        int u = order[idx];
        for (int v = 0; v < k; ++v) {
            if (!vis[v] && (B.mat[u * k + v].a != 0 || B.mat[u * k + v].b != 0)) {
                vis[v] = true;
                parent[v] = u;
                order.push_back(v);
            }
        }
    }
    if ((int)order.size() != k) return false;

    // Precompute neighbor lists in already-placed prefix for each position in order
    vector<int> pos_in_order(k);
    for (int t = 0; t < k; ++t) pos_in_order[order[t]] = t;

    vector<int> pi(k, -1);
    vector<Eis> u_scale(k);
    vector<bool> usedA(k, false);

    auto find_unit_ratio = [&](const Eis& target, const Eis& src, Eis& out) -> bool {
        // Need conj(u_p) * src * u_i == target  =>  u_i = target * u_p * conj(src) / norm(src)
        // Simply test the 6 units!
        for (const Eis& unit : UNITS) {
            if (src * unit == target) {
                out = unit;
                return true;
            }
        }
        return false;
    };

    auto dfs = [&](auto& self, int step) -> bool {
        if (step == k) return true;
        int b_v = order[step];
        int b_p = parent[b_v];
        for (int a_v = 0; a_v < k; ++a_v) {
            if (usedA[a_v]) continue;
            if (vnA[a_v] != vnB[b_v]) continue;

            Eis uv{1, 0};
            if (b_p != -1) {
                int a_p = pi[b_p];
                const Eis& entryA = A.mat[a_p * k + a_v];
                const Eis& entryB = B.mat[b_p * k + b_v];
                if (norm(entryA) != norm(entryB)) continue;
                // Want conj(u_p) * entryA * uv == entryB  =>  entryA * uv == u_p * entryB
                if (!find_unit_ratio(u_scale[b_p] * entryB, entryA, uv)) continue;
            }

            // Check consistency with all already mapped vertices
            bool ok = true;
            for (int prev = 0; prev < step; ++prev) {
                int b_q = order[prev];
                int a_q = pi[b_q];
                // B[b_q, b_v] must equal conj(u_q) * A[a_q, a_v] * uv
                if (B.mat[b_q * k + b_v] != conj(u_scale[b_q]) * A.mat[a_q * k + a_v] * uv) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;

            pi[b_v] = a_v;
            u_scale[b_v] = uv;
            usedA[a_v] = true;
            if (self(self, step + 1)) return true;
            usedA[a_v] = false;
            pi[b_v] = -1;
        }
        return false;
    };

    return dfs(dfs, 0);
}

static uint64_t hash_key(const Comp& C) {
    uint64_t h = static_cast<uint64_t>(C.k) * 1000003ULL + static_cast<uint64_t>(C.u);
    for (int64_t c : C.charpoly) {
        h ^= static_cast<uint64_t>(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    for (int s : C.norm_deg_sig) {
        h ^= static_cast<uint64_t>(s) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

int main(int argc, char** argv) {
    auto t_start = chrono::steady_clock::now();

    // 1. Build L and L U -L
    set<Eis> L_set;
    for (int n0 = 0; n0 <= 15; ++n0) {
        for (int n1 = 0; n1 <= 15 - n0; ++n1) {
            int n2 = 15 - n0 - n1;
            int a = n0 - n2;
            int b = n1 - n2;
            if (a % 3 == 0 && b % 3 == 0 && (a != 0 || b != 0)) {
                L_set.insert({a / 3, b / 3});
            }
        }
    }
    if (L_set.size() != 45) throw runtime_error("Expected |L| = 45");
    set<Eis> Lm_set = L_set;
    for (const Eis& z : L_set) Lm_set.insert(-z);
    if (Lm_set.size() != 60) throw runtime_error("Expected |L U -L| = 60");

    // 2. Filter entries surviving the 2-vertex determinant bound rho_2 > B/15^15
    vector<Eis> alphabet;
    alphabet.push_back({0, 0});
    for (const Eis& z : Lm_set) {
        i128 det2 = 25 - norm(z);
        if (passes_det_threshold(2, det2)) alphabet.push_back(z);
    }
    // Anchor representatives (one per +-mu_3 orbit of nonzero alphabet entries)
    vector<Eis> anchors;
    set<Eis> seen_orb;
    for (size_t i = 1; i < alphabet.size(); ++i) {
        if (seen_orb.count(alphabet[i])) continue;
        anchors.push_back(alphabet[i]);
        for (const Eis& u : UNITS) seen_orb.insert(alphabet[i] * u);
    }
    cout << "|L|=" << L_set.size() << ", |L U -L|=" << Lm_set.size()
         << ", nonzero alphabet=" << (alphabet.size() - 1)
         << ", anchors=" << anchors.size() << endl;

    // Sort nonzero alphabet by norm ascending for fast DFS budget pruning
    vector<Eis> nz_alpha(alphabet.begin() + 1, alphabet.end());
    sort(nz_alpha.begin(), nz_alpha.end(), [](const Eis& x, const Eis& y) {
        return norm(x) != norm(y) ? norm(x) < norm(y) : x < y;
    });
    sort(anchors.begin(), anchors.end(), [](const Eis& x, const Eis& y) {
        return norm(x) != norm(y) ? norm(x) < norm(y) : x < y;
    });

    vector<vector<Comp>> levels(20);
    // k = 1: 1x1 zero matrix
    {
        Comp c1;
        c1.k = 1;
        c1.u = 0;
        c1.mat = {{0, 0}};
        compute_spectral(c1);
        levels[1].push_back(move(c1));
    }

    size_t total_classes = 1;
    int max_k = 1;

    for (int k = 1; k < 19; ++k) {
        if (levels[k].empty()) break;
        unordered_map<uint64_t, vector<Comp>> buckets;
        size_t raw_candidates = 0;
        size_t det_passed = 0;

        for (const Comp& base : levels[k]) {
            int rem_budget = 18 - base.u;
            if (rem_budget <= 0) continue;

            // Safe Schur upper bound on ||x||^2:
            // lambda_max(T_base) <= sqrt(2 * base.u), use integer upper bound L_base = ceil(sqrt(2*u))
            int L_base = 0;
            while (L_base * L_base < 2 * base.u) L_base++;
            // det(5I+T_new)*5^(15-(k+1)) >= B_RED_NUM and det <= det_base * (5 - ||x||^2 / (5 + L_base))
            // So ||x||^2 <= (5 + L_base) * (5 - B_RED_NUM / (det_base * 5^(14-k)))
            // In exact integers (for k+1 <= 15):
            // ||x||^2 * det_base * 5^(14-k) <= (5 + L_base) * (5 * det_base * 5^(14-k) - B_RED_NUM)
            int max_x_norm = rem_budget;
            if (k + 1 <= 15) {
                i128 p5 = pow5(14 - k);
                i128 rhs = (i128)(5 + L_base) * (base.det5I * pow5(15 - k) - B_RED_NUM);
                i128 denom = base.det5I * p5;
                if (rhs <= 0) continue;
                i128 bound_norm = rhs / denom; // inclusive threshold
                if (bound_norm < max_x_norm) max_x_norm = static_cast<int>(bound_norm);
            }
            if (max_x_norm < 1) continue;

            // Enumerate anchored nonzero columns x of length k with sum norm(x_i) <= max_x_norm
            vector<Eis> col(k, {0, 0});
            auto dfs_col = [&](auto& self, int pos, int used_norm, bool seen_nz) -> void {
                if (pos == k) {
                    if (!seen_nz) return;
                    raw_candidates++;
                    // Compute det(5I + T_new) = 5 * det(5I + T_base) - x^* adj(5I + T_base) x
                    Eis128 quad{0, 0};
                    for (int i = 0; i < k; ++i) {
                        if (col[i].a == 0 && col[i].b == 0) continue;
                        Eis128 ci_conj{conj(col[i]).a, conj(col[i]).b};
                        Eis128 row_sum{0, 0};
                        for (int j = 0; j < k; ++j) {
                            if (col[j].a == 0 && col[j].b == 0) continue;
                            Eis128 cj{col[j].a, col[j].b};
                            row_sum = row_sum + base.adj5I[i * k + j] * cj;
                        }
                        quad = quad + ci_conj * row_sum;
                    }
                    if (quad.b != 0) throw runtime_error("Non-real Hermitian quadratic form");
                    i128 det_new = 5 * base.det5I - quad.a;
                    if (!passes_det_threshold(k + 1, det_new)) return;
                    det_passed++;

                    Comp cand;
                    cand.k = k + 1;
                    cand.u = base.u + used_norm;
                    cand.mat.resize((k + 1) * (k + 1));
                    for (int i = 0; i < k; ++i) {
                        for (int j = 0; j < k; ++j) {
                            cand.mat[i * (k + 1) + j] = base.mat[i * k + j];
                        }
                        cand.mat[i * (k + 1) + k] = col[i];
                        cand.mat[k * (k + 1) + i] = conj(col[i]);
                    }
                    cand.mat[k * (k + 1) + k] = {0, 0};
                    compute_spectral(cand);
                    if (cand.det5I != det_new) throw runtime_error("det mismatch!");

                    uint64_t hk = hash_key(cand);
                    auto& bucket = buckets[hk];
                    for (const Comp& existing : bucket) {
                        if (is_equivalent(existing, cand)) return;
                    }
                    bucket.push_back(move(cand));
                    return;
                }

                // Choice 0: col[pos] = 0
                col[pos] = {0, 0};
                self(self, pos + 1, used_norm, seen_nz);

                // Nonzero choices
                const vector<Eis>& choices = seen_nz ? nz_alpha : anchors;
                for (const Eis& val : choices) {
                    int nval = static_cast<int>(norm(val));
                    if (used_norm + nval > max_x_norm) break; // sorted by norm!
                    col[pos] = val;
                    self(self, pos + 1, used_norm + nval, true);
                }
                col[pos] = {0, 0};
            };
            dfs_col(dfs_col, 0, 0, false);
        }

        for (auto& kv : buckets) {
            for (Comp& c : kv.second) {
                levels[k + 1].push_back(move(c));
            }
        }
        if (!levels[k + 1].empty()) {
            max_k = k + 1;
            total_classes += levels[k + 1].size();
        }
        cout << "k=" << (k + 1) << ": raw=" << raw_candidates
             << ", det_passed=" << det_passed
             << ", unique_classes=" << levels[k + 1].size() << endl;
    }

    auto t_end = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t_end - t_start).count();
    cout << "TOTAL classes (including k=1): " << total_classes
         << " (excluding k=1: " << (total_classes - 1) << ")"
         << ", max_k=" << max_k << ", elapsed=" << elapsed << "s" << endl;

    // Write outputs if requested: argv[1]=tsv_all, argv[2]=summary_json
    if (argc >= 2) {
        ofstream tsv(argv[1]);
        tsv << "k\tu\tdet5I\talpha\thas_deg1\tcharpoly\tentries\n";
        for (int k = 1; k <= max_k; ++k) {
            for (const Comp& c : levels[k]) {
                tsv << c.k << "\t" << c.u << "\t" << static_cast<long long>(c.det5I)
                    << "\t" << c.alpha << "\t" << (c.has_deg1 ? 1 : 0) << "\t";
                for (int i = 0; i < c.k; ++i) {
                    if (i) tsv << ",";
                    tsv << c.charpoly[i];
                }
                tsv << "\t";
                bool first_e = true;
                for (int i = 0; i < c.k; ++i) {
                    for (int j = i + 1; j < c.k; ++j) {
                        const Eis& e = c.mat[i * c.k + j];
                        if (e.a != 0 || e.b != 0) {
                            if (!first_e) tsv << ";";
                            first_e = false;
                            tsv << i << ":" << j << ":" << e.a << ":" << e.b;
                        }
                    }
                }
                tsv << "\n";
            }
        }
    }
    if (argc >= 3) {
        ofstream js(argv[2]);
        js << "{\n";
        js << "  \"total_classes_including_k1\": " << total_classes << ",\n";
        js << "  \"total_classes_excluding_k1\": " << (total_classes - 1) << ",\n";
        js << "  \"max_vertices\": " << max_k << ",\n";
        js << "  \"alphabet_L_size\": " << L_set.size() << ",\n";
        js << "  \"alphabet_L_union_negL_size\": " << Lm_set.size() << ",\n";
        js << "  \"surviving_2vertex_nonzero_entries\": " << (alphabet.size() - 1) << ",\n";
        js << "  \"counts_by_order\": {\n";
        for (int k = 1; k <= max_k; ++k) {
            js << "    \"" << k << "\": " << levels[k].size() << (k < max_k ? "," : "") << "\n";
        }
        js << "  },\n";
        js << "  \"counts_by_weight\": {\n";
        map<int, size_t> by_u;
        for (int k = 1; k <= max_k; ++k) {
            for (const Comp& c : levels[k]) by_u[c.u]++;
        }
        for (auto it = by_u.begin(); it != by_u.end(); ++it) {
            auto nxt = next(it);
            js << "    \"" << it->first << "\": " << it->second << (nxt != by_u.end() ? "," : "") << "\n";
        }
        js << "  }\n";
        js << "}\n";
    }
    return 0;
}
