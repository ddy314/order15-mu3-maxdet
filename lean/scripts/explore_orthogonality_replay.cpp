// Compare the symmetry-reduced capacity search with ordinary clique replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <fstream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
constexpr Mask all_columns = (1 << 15) - 1;
struct Row {
    std::array<Mask, 3> mask{};
};

Row add(const Row& a, const Row& b) {
    Row result;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            result.mask[(i + j) % 3] |= a.mask[i] & b.mask[j];
    return result;
}

Row encode(const std::array<int, 15>& word) {
    Row result;
    for (int j = 0; j < 15; ++j) result.mask[word[j]] |= Mask{1} << j;
    return result;
}

bool orthogonal(const Row& a, const Row& b) {
    const auto& x = a.mask;
    const auto& y = b.mask;
    return __builtin_popcount((x[0] & y[0]) | (x[1] & y[1]) | (x[2] & y[2])) == 5
        && __builtin_popcount((x[1] & y[0]) | (x[2] & y[1]) | (x[0] & y[2])) == 5;
}

int score(const Row& row) {
    int result = 0;
    for (Mask m : row.mask) {
        int count = __builtin_popcount(m);
        result += count * count;
    }
    return result;
}

Mask same_next(const Row& row) {
    Mask result = 0;
    for (Mask m : row.mask) result |= m & (m >> 1);
    return result;
}

bool sorted_at(Mask neighbors, const Row& row) {
    const auto& x = row.mask;
    return (neighbors & ((x[1] & (x[0] >> 1))
        | (x[2] & ((x[0] | x[1]) >> 1)))) == 0;
}

std::vector<Row> common_rows(const Row& second) {
    std::vector<Row> result;
    for (Mask a = 0; a <= all_columns; a += 2) {
        if (__builtin_popcount(a) != 5) continue;
        Mask available = all_columns ^ (a | 1);
        for (Mask b = available; b; b = (b - 1) & available) {
            if (__builtin_popcount(b) != 5) continue;
            Row row{{all_columns ^ (a | b), a, b}};
            if (orthogonal(row, second)) result.push_back(row);
        }
    }
    return result;
}

struct Counters {
    std::uint64_t nodes = 0;
    std::uint64_t color_prunes = 0;
    std::uint64_t color_entries = 0;
    std::uint64_t branches = 0;
};

using Graph = std::vector<std::vector<bool>>;

bool contains_clique(const Graph& edges, const std::vector<int>& vertices,
                     unsigned need, Counters& counters) {
    ++counters.nodes;
    if (vertices.size() < need) return false;
    if (need == 1) return true;
    std::vector<std::vector<int>> colors;
    for (int vertex : vertices) {
        auto color = std::find_if(colors.begin(), colors.end(), [&](const auto& group) {
            return std::none_of(group.begin(), group.end(), [&](int u) { return edges[vertex][u]; });
        });
        if (color == colors.end()) colors.push_back({vertex});
        else color->push_back(vertex);
    }
    if (colors.size() < need) {
        ++counters.color_prunes;
        counters.color_entries += vertices.size();
        return false;
    }
    std::vector<int> tail;
    for (int u : vertices) {
        std::vector<int> neighbors;
        for (int v : tail)
            if (edges[u][v]) neighbors.push_back(v);
        ++counters.branches;
        if (contains_clique(edges, neighbors, need - 1, counters)) return true;
        tail.push_back(u);
    }
    return false;
}

// Sorting inside each stabilizer cell gives an invariant key on its orbits.
// The smallest orbit among the rows of a prospective clique may be chosen first.
unsigned orbit_key(Mask cells, const Row& row) {
    unsigned code = 0;
    for (int first = 0; first < 15;) {
        int last = first;
        while (cells & (Mask{1} << last)) ++last;
        const Mask interval = ((Mask{1} << (last + 1)) - 1) ^ ((Mask{1} << first) - 1);
        for (unsigned phase = 0; phase < 3; ++phase)
            for (Mask bits = row.mask[phase] & interval; bits; bits &= bits - 1)
                code = 3 * code + phase;
        first = last + 1;
    }
    return code;
}

struct OrbitCounters {
    std::array<std::uint64_t, 7> nodes{}, branches{}, scanned{};
};

bool orbit_search(const Graph& edges, const std::vector<Row>& rows,
                  const std::vector<int>& pool, const std::vector<int>& chosen,
                  Mask cells, int threshold, OrbitCounters& counters) {
    const unsigned depth = chosen.size();
    ++counters.nodes[depth];
    if (pool.size() < 7 - depth) return false;
    std::vector<unsigned> keys;
    for (int u : pool) keys.push_back(orbit_key(cells, rows[u]));
    for (unsigned i = 0; i < pool.size(); ++i) {
        const int u = pool[i];
        if (!sorted_at(cells, rows[u])) continue;
        ++counters.branches[depth];
        if (depth == 6) return true;
        std::vector<int> next;
        for (unsigned j = 0; j < pool.size(); ++j) {
            const int v = pool[j];
            ++counters.scanned[depth];
            if (keys[j] < keys[i] || !edges[u][v]) continue;
            const Row sum = add(rows[u], rows[v]);
            if (std::any_of(chosen.begin(), chosen.end(), [&](int w) {
                return score(add(rows[w], sum)) > threshold;
            })) continue;
            next.push_back(v);
        }
        auto extended = chosen;
        extended.push_back(u);
        if (orbit_search(edges, rows, next, extended, cells & same_next(rows[u]), threshold, counters))
            return true;
    }
    return false;
}

// Match the order of List.sublistsLen by considering exclusion first.
void subsets(const std::vector<int>& columns, unsigned pos, unsigned count,
             Mask chosen, std::vector<Mask>& out) {
    if (count == 0) {
        out.push_back(chosen);
        return;
    }
    if (columns.size() - pos < count) return;
    subsets(columns, pos + 1, count, chosen, out);
    subsets(columns, pos + 1, count - 1, chosen | (Mask{1} << columns[pos]), out);
}

std::vector<std::pair<Mask, Mask>> slots(int phase, const std::array<unsigned, 3>& counts) {
    std::vector<int> columns;
    for (int i = std::max(1, phase * 5); i < (phase + 1) * 5; ++i) columns.push_back(i);
    const unsigned zero = counts[phase];
    if (phase == 0 && zero == 0) return {};
    std::vector<Mask> zero_slots;
    subsets(columns, 0, zero - (phase == 0), 0, zero_slots);
    std::vector<std::pair<Mask, Mask>> result;
    for (Mask z : zero_slots) {
        std::vector<int> remain;
        for (int i : columns) if (!(z & (Mask{1} << i))) remain.push_back(i);
        std::vector<Mask> one_slots;
        subsets(remain, 0, counts[(phase + 1) % 3], 0, one_slots);
        for (Mask o : one_slots) result.emplace_back(z, o);
    }
    return result;
}

// The profiles also fix the list order used by the kernel's coverage check.
std::vector<std::vector<Row>> pool_profiles(const Row& zero, const Row& second,
                                           const Row& third, int threshold) {
    std::vector<std::vector<Row>> result;
    for (unsigned x = 0; x <= 5; ++x)
        for (unsigned y = 0; y <= 5 - x; ++y) {
            const std::array<unsigned, 3> counts{x, y, 5 - x - y};
            auto& profile = result.emplace_back();
            for (auto a : slots(0, counts))
                for (auto b : slots(1, counts))
                    for (auto c : slots(2, counts)) {
                        Mask z = 1 | a.first | b.first | c.first;
                        Mask o = a.second | b.second | c.second;
                        Row row{{z, o, all_columns ^ (z | o)}};
                        if (orthogonal(row, third) && score(add(add(zero, second), row)) <= threshold
                            && score(add(add(zero, third), row)) <= threshold
                            && score(add(add(second, third), row)) <= threshold) profile.push_back(row);
                    }
        }
    return result;
}

void write_pool(std::ostream& out, const std::vector<std::vector<Row>>& profiles,
                const std::string& name) {
    out << "def " << name << " : ℕ → List PackedPhaseRow\n";
    for (unsigned i = 0; i < profiles.size(); ++i) {
        out << "  | " << i << " => [";
        bool empty = true;
        for (const auto& row : profiles[i]) {
            if (!empty) out << ",";
            empty = false;
            out << "\n    packedPhaseRowOfMasks " << row.mask[0] << " " << row.mask[1]
                << " " << row.mask[2];
        }
        out << (empty ? "]\n" : "\n  ]\n");
    }
    out << "  | _ => []\n";
}

struct VertexMask {
    std::vector<std::uint64_t> words;

    void set(unsigned i) {
        if (words.size() <= i / 64) words.resize(i / 64 + 1);
        words[i / 64] |= std::uint64_t{1} << (i % 64);
    }
};

void hex_mask(std::ostream& out, const VertexMask& mask) {
    if (mask.words.empty()) {
        out << "0x0";
        return;
    }
    out << "0x" << std::hex << mask.words.back();
    for (unsigned i = mask.words.size() - 1; i > 0; --i)
        out << std::setw(16) << std::setfill('0') << mask.words[i - 1];
    out << std::dec << std::setfill(' ');
}

void write_graph(std::ostream& out, unsigned type, const Row& second,
                 const Row& third, int threshold, const std::vector<std::vector<Row>>& profiles) {
    out << "import Det15.CapacityBitsets\n\nnamespace Det15.OrthogonalCapacity\n\n"
           "namespace CapacityType" << type << "\n\n"
           "-- Generated by scripts/explore_orthogonality_replay.cpp.\n";
    write_pool(out, profiles, "profiles");
    std::vector<Row> rows;
    for (const auto& profile : profiles) rows.insert(rows.end(), profile.begin(), profile.end());
    std::array<std::array<VertexMask, 15>, 3> stripes;
    std::vector<VertexMask> graph(rows.size());
    for (unsigned i = 0; i < rows.size(); ++i) {
        for (int d = 0; d < 3; ++d)
            for (int j = 0; j < 15; ++j)
                if (rows[i].mask[d] & (Mask{1} << j)) stripes[d][j].set(i);
        for (unsigned j = 0; j < i; ++j) {
            if (!orthogonal(rows[i], rows[j])) continue;
            const Row sum = add(rows[i], rows[j]);
            if (score(sum) > threshold || score(add(second, sum)) > threshold
                || score(add(third, sum)) > threshold) continue;
            graph[i].set(j);
            graph[j].set(i);
        }
    }
    out << "\ndef stripes : CapacityBitset.Stripes := ⟨";
    for (unsigned d = 0; d < 3; ++d) {
        if (d) out << ",\n  ";
        out << "![";
        for (unsigned j = 0; j < 15; ++j) {
            if (j) out << ",";
            out << "\n    ";
            hex_mask(out, stripes[d][j]);
        }
        out << "]";
    }
    out << "⟩\n\ndef adjacencyChunk : ℕ → Array Nat\n";
    constexpr unsigned chunk_size = 32;
    for (unsigned base = 0; base < rows.size(); base += chunk_size) {
        out << "  | " << base / chunk_size << " => #[";
        for (unsigned i = base; i < std::min<unsigned>(base + chunk_size, rows.size()); ++i) {
            if (i != base) out << ",";
            out << "\n    ";
            hex_mask(out, graph[i]);
        }
        out << "]\n";
    }
    const Mask cells = same_next(second) & same_next(third) & ~Mask{1};
    out << "  | _ => #[]\n\ndef roots : List Nat := [";
    bool first = true;
    for (unsigned i = 0; i < rows.size(); ++i)
        if (sorted_at(cells, rows[i])) {
            if (!first) out << ", ";
            first = false;
            out << i;
        }
    out << "]\n\nend CapacityType" << type << "\n\nend Det15.OrthogonalCapacity\n";
    if (!out) throw std::runtime_error("graph data generation");
}

// The first two variable rows impose extra maximal-triple constraints on
// every leaf and on every edge within that leaf.
void measure_triple_leaves(unsigned type, const Row& second, const Row& third,
                           int threshold, const std::vector<Row>& pool, const Graph& edges) {
    const Mask cells = same_next(second) & same_next(third) & ~Mask{1};
    unsigned leaves = 0, max_vertices = 0, nontrivial = 0;
    std::uint64_t vertices = 0;
    Counters counters;
    for (unsigned i = 0; i < pool.size(); ++i) {
        if (!sorted_at(cells, pool[i])) continue;
        const Mask refined = cells & same_next(pool[i]);
        std::vector<unsigned> neighbors;
        for (unsigned v = 0; v < pool.size(); ++v)
            if (edges[i][v]) neighbors.push_back(v);
        for (unsigned j : neighbors) {
            if (!sorted_at(refined, pool[j])) continue;
            ++leaves;
            const Row sum = add(pool[i], pool[j]);
            std::vector<const Row*> leaf;
            std::vector<unsigned> indices;
            for (unsigned k : neighbors)
                if (edges[j][k] && score(add(sum, pool[k])) <= threshold) {
                    leaf.push_back(&pool[k]);
                    indices.push_back(k);
                }
            const unsigned count = leaf.size();
            vertices += count;
            max_vertices = std::max(max_vertices, count);
            if (count < 5) continue;
            ++nontrivial;
            Graph local(count, std::vector<bool>(count));
            for (unsigned a = 0; a < count; ++a)
                for (unsigned b = 0; b < a; ++b) {
                    if (!edges[indices[a]][indices[b]]) continue;
                    const Row both = add(*leaf[a], *leaf[b]);
                    if (score(add(both, pool[i])) <= threshold && score(add(both, pool[j])) <= threshold)
                        local[a][b] = local[b][a] = true;
                }
            std::vector<int> local_vertices;
            for (unsigned a = 0; a < count; ++a) local_vertices.push_back(a);
            if (contains_clique(local, local_vertices, 5, counters))
                throw std::runtime_error("unexpected clique in triple-restricted leaf");
        }
    }
    std::cout << "type=" << type << " triple_leaves=" << leaves << " nontrivial=" << nontrivial
              << " vertices=" << vertices << " max_vertices=" << max_vertices
              << " nodes=" << counters.nodes << " coloring_prunes=" << counters.color_prunes
              << " color_entries=" << counters.color_entries << '\n';
}

int main(int argc, char** argv) {
    if (argc != 1 && argc != 2 && (argc != 4 || std::string(argv[1]) != "--graph"))
        throw std::runtime_error("usage: explore [fourth-pool output | --graph type output | --triple-leaves]");
    const Row zero{{all_columns, 0, 0}};
    const Row second = encode({0,0,0,0,0,1,1,1,1,1,2,2,2,2,2});
    const auto common = common_rows(second);
    if (common.size() != 37251) throw std::runtime_error("common row count");
    const std::array<Row, 4> thirds = {
        encode({0,0,0,0,1,0,2,2,2,2,1,1,1,1,2}),
        encode({0,0,0,1,1,0,0,2,2,2,1,1,1,2,2}),
        encode({0,0,0,1,2,0,1,2,2,2,0,1,1,1,2}),
        encode({0,0,1,1,2,0,0,1,2,2,0,1,1,2,2})
    };
    const bool triple_leaves = argc == 2 && std::string(argv[1]) == "--triple-leaves";
    if (argc == 2 && !triple_leaves) {
        std::ofstream out(argv[1]);
        out << "import Det15.OrthogonalCapacity\n\nnamespace Det15.OrthogonalCapacity\n\n"
               "-- Generated by scripts/explore_orthogonality_replay.cpp.\n";
        write_pool(out, pool_profiles(zero, second, thirds[3], 81), "fourthCapacityPool");
        out << "\nend Det15.OrthogonalCapacity\n";
        if (!out) throw std::runtime_error("fourth pool generation");
    }
    const std::array<int, 4> thresholds = {153,117,99,81};
    if (argc == 4) {
        const unsigned type = std::stoul(argv[2]);
        if (type < 1 || type > 3) throw std::runtime_error("graph type must be 1, 2 or 3");
        const Row& third = thirds[type - 1];
        const int threshold = thresholds[type - 1];
        std::ofstream out(argv[3]);
        write_graph(out, type, second, third, threshold, pool_profiles(zero, second, third, threshold));
        return 0;
    }
    for (unsigned t = 0; t < thirds.size(); ++t) {
        const Row& third = thirds[t];
        const int threshold = thresholds[t];
        const Mask cells = same_next(second) & same_next(third) & ~Mask{1};
        std::vector<Row> pool;
        for (const Row& row : common)
            if (orthogonal(row, third) && score(add(add(zero, second), row)) <= threshold
                && score(add(add(zero, third), row)) <= threshold
                && score(add(add(second, third), row)) <= threshold)
                pool.push_back(row);

        Graph edges(pool.size(), std::vector<bool>(pool.size()));
        unsigned edge_count = 0;
        for (unsigned i = 0; i < pool.size(); ++i)
            for (unsigned j = 0; j < i; ++j) {
                if (!orthogonal(pool[i], pool[j])) continue;
                const Row sum = add(pool[i], pool[j]);
                if (score(sum) > threshold || score(add(second, sum)) > threshold
                    || score(add(third, sum)) > threshold) continue;
                edges[i][j] = edges[j][i] = true;
                ++edge_count;
            }

        if (triple_leaves) {
            measure_triple_leaves(t + 1, second, third, threshold, pool, edges);
            continue;
        }
        unsigned first_count = 0, second_count = 0, large_leaves = 0;
        std::uint64_t leaf_vertices = 0;
        Counters counters;
        for (unsigned i = 0; i < pool.size(); ++i) {
            if (!sorted_at(cells, pool[i])) continue;
            ++first_count;
            const Mask refined = cells & same_next(pool[i]);
            std::vector<int> neighbors;
            for (unsigned j = 0; j < pool.size(); ++j)
                if (edges[i][j]) neighbors.push_back(j);
            for (int j : neighbors) {
                if (!sorted_at(refined, pool[j])) continue;
                ++second_count;
                std::vector<int> leaf;
                for (int k : neighbors)
                    if (edges[j][k]) leaf.push_back(k);
                if (leaf.size() >= 5) ++large_leaves;
                leaf_vertices += leaf.size();
                if (contains_clique(edges, leaf, 5, counters))
                    throw std::runtime_error("unexpected clique in reduced pool");
            }
        }
        std::cout << "type=" << t + 1 << " candidates=" << pool.size() << " edges=" << edge_count
                  << " first=" << first_count << " second=" << second_count
                  << " nontrivial_leaves=" << large_leaves << " leaf_vertices=" << leaf_vertices
                  << " nodes=" << counters.nodes << " coloring_prunes=" << counters.color_prunes
                  << " color_entries=" << counters.color_entries << " branches=" << counters.branches
                  << '\n';
        std::vector<int> indices;
        for (unsigned i = 0; i < pool.size(); ++i) indices.push_back(i);
        OrbitCounters orbit;
        if (orbit_search(edges, pool, indices, {}, cells, threshold, orbit))
            throw std::runtime_error("unexpected clique in stabilizer search");
        for (unsigned depth = 0; depth < orbit.nodes.size(); ++depth)
            std::cout << "type=" << t + 1 << " depth=" << depth << " orbit_nodes=" << orbit.nodes[depth]
                      << " orbit_branches=" << orbit.branches[depth]
                      << " orbit_scans=" << orbit.scanned[depth] << '\n';
    }
}
