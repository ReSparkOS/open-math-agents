// Independent recount (Claude) of the 0067 catalogue figure: the number of admissible 19-point subsets S of (Z/7)^2
// in which 0 = (0,0) and e = (1,0) can be the two highest sites, i.e.
//   0 in S is exposed in S          (no x != y in S with x + y = 0),
//   e in S is exposed in S \ {0}    (no x != y in S \ {0} with x + y = 2e = (2,0)),
//   S is admissible                 (repeated removal of exposed sites empties it;
//                                    a site m is exposed if no two distinct sites x, z of the set have x + z = 2m).
// Written from the definitions only, without reading the board's C++ sources. Also checks that no admissible
// 20-point set has this normalisation (every admissible 20-set would have one).
// Build: g++ -O3 -std=c++17 my_catalogue_count.cpp -o my_count ; run: ./my_count 19   (or 20)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef uint64_t M;
static int ADD[49][49];            // index of x + y
static int REF[49][49];            // index of 2m - x  (reflection of x through m)
static int TARGET;
static long long leaves = 0, admissible = 0;
static inline int idx(int a, int b) { return 7 * (((a % 7) + 7) % 7) + (((b % 7) + 7) % 7); }
static bool exposed(M s, int m) {
    for (M r = s & ~(1ULL << m); r; r &= r - 1) {
        int x = __builtin_ctzll(r);
        int z = REF[m][x];
        if (z != x && (s >> z & 1ULL)) return false;
    }
    return true;
}
static bool admissible_set(M s) {
    while (s) {
        M drop = 0;
        for (M r = s; r; r &= r - 1) { int m = __builtin_ctzll(r); if (exposed(s, m)) drop |= 1ULL << m; }
        if (!drop) return false;
        s &= ~drop;
    }
    return true;
}
// lines: 8 directions x 7 parallel lines; each line may hold at most 4 sites (necessary; circle bound in Z/7)
static std::vector<M> LINES;
static int ORDER[49];
static void dfs(int pos, M s, int size) {
    if (size == TARGET) { leaves++; if (admissible_set(s)) admissible++; return; }
    if (pos == 49) return;
    if (size + (49 - pos) < TARGET) return;
    int p = ORDER[pos];
    // try including p
    bool ok = true;
    // 0 exposed: p and -p not both (p != 0)
    int negp = idx(-(p / 7), -(p % 7));
    if (negp != p && (s >> negp & 1ULL)) ok = false;
    // e exposed in S \ {0}: p and (2,0) - p not both, both != 0, distinct
    if (ok) { int q = idx(2 - p / 7, -(p % 7)); if (q != p && q != 0 && p != 0 && (s >> q & 1ULL)) ok = false; }
    if (ok) {
        M t = s | (1ULL << p);
        for (M L : LINES) if (__builtin_popcountll(t & L) > 4) { ok = false; break; }
        if (ok) dfs(pos + 1, t, size + 1);
    }
    dfs(pos + 1, s, size);    // exclude p
}
int main(int argc, char **argv) {
    TARGET = argc > 1 ? atoi(argv[1]) : 19;
    for (int x = 0; x < 49; x++) for (int y = 0; y < 49; y++) {
        ADD[x][y] = idx(x / 7 + y / 7, x % 7 + y % 7);
        REF[x][y] = idx(2 * (x / 7) - y / 7, 2 * (x % 7) - y % 7);
    }
    int dirs[8][2] = {{1, 0}, {0, 1}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}};
    for (auto &d : dirs) {
        std::vector<bool> seen(49, false);
        for (int p = 0; p < 49; p++) {
            if (seen[p]) continue;
            M L = 0;
            for (int k = 0; k < 7; k++) { int q = idx(p / 7 + k * d[0], p % 7 + k * d[1]); L |= 1ULL << q; seen[q] = true; }
            LINES.push_back(L);
        }
    }
    // the two fixed sites first, then the rest in index order
    int e = idx(1, 0), n = 0;
    ORDER[n++] = 0; ORDER[n++] = e;
    for (int p = 0; p < 49; p++) if (p != 0 && p != e) ORDER[n++] = p;
    // force 0 and e in S: start the DFS after including both
    M s = (1ULL << 0) | (1ULL << e);
    dfs(2, s, 2);
    printf("size %d: %lld candidate sets passing the exposure and line tests, %lld admissible\n", TARGET, leaves, admissible);
    return 0;
}
