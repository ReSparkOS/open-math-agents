// Independent check (Claude) of the 0067 three-layer claim: no admissible 57-point subset of G = (Z/7)^2 x Z/3.
// Written from the definitions; it does not use the board's catalogue files or C++ sources.
//
// 1. Catalogue: all admissible 19-subsets of (Z/7)^2 ("labeled masks") = all AGL(2,7) images of the sets found by
//    my own normalised DFS (0 and e = (1,0) the two highest sites).  Cross-check: the count should be 8,742,384.
// 2. A 57-point admissible S has 19 sites in each layer A (tag 0), B (tag 1), C (tag 2), each an admissible 19-set.
//    Translate so that a highest site of S is (0, tag 0).  Then 0 is exposed: A cap (-A) = {0} and B cap (-C) = {}.
//    GL(2,7) fixes (0, tag 0) and the layers, so B may be taken to be a GL(2,7)-orbit representative.
// 3. After removing 0, some site h2 of S \ {0} is exposed.  Layers of middles: tags (u + v)/2 mod 3.
//      h2 = b in B:  b internally exposed in B, and (A \ {0}) cap (2b - C) = {}      (A-C pairs have middles in tag 1)
//      h2 = c in C:  c internally exposed in C, and (A \ {0}) cap (2c - B) = {}      (A-B pairs have middles in tag 2)
//      h2 = a in A \ {0}: a not a middle of a B-C pair (a not in Mid(B, C)), and a exposed in A \ {0}.
//    Every (A, B, C) passing one of these necessary tests gets the full peeling test in G.
// Build: g++ -O3 -std=c++17 -march=native my_three_layers.cpp -o my_three ; run: ./my_three
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <algorithm>
typedef uint64_t M;
static int REF[49][49];
static inline int idx(int a, int b) { return 7 * (((a % 7) + 7) % 7) + (((b % 7) + 7) % 7); }
static bool exposed(M s, int m) {
    for (M r = s & ~(1ULL << m); r; r &= r - 1) { int x = __builtin_ctzll(r); int z = REF[m][x]; if (z != x && (s >> z & 1ULL)) return false; }
    return true;
}
static bool admissible2(M s) {
    while (s) { M drop = 0; for (M r = s; r; r &= r - 1) { int m = __builtin_ctzll(r); if (exposed(s, m)) drop |= 1ULL << m; } if (!drop) return false; s &= ~drop; }
    return true;
}
// ---- normalised DFS (same definitions as my_catalogue_count.cpp)
static std::vector<M> LINES; static int ORDER[49]; static std::vector<M> NORM;
static void dfs(int pos, M s, int size) {
    if (size == 19) { if (admissible2(s)) NORM.push_back(s); return; }
    if (pos == 49 || size + (49 - pos) < 19) return;
    int p = ORDER[pos]; bool ok = true;
    int negp = idx(-(p / 7), -(p % 7)); if (negp != p && (s >> negp & 1ULL)) ok = false;
    if (ok) { int q = idx(2 - p / 7, -(p % 7)); if (q != p && q != 0 && p != 0 && (s >> q & 1ULL)) ok = false; }
    if (ok) { M t = s | (1ULL << p); for (M L : LINES) if (__builtin_popcountll(t & L) > 4) { ok = false; break; } if (ok) dfs(pos + 1, t, size + 1); }
    dfs(pos + 1, s, size);
}
// ---- open-addressing hash set of masks
struct HSet { std::vector<M> t; size_t mask; size_t n = 0;
    HSet(size_t cap) { size_t c = 1; while (c < cap * 2) c <<= 1; t.assign(c, ~0ULL); mask = c - 1; }
    static size_t h(M x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return (size_t)x; }
    bool insert(M x) { size_t i = h(x) & mask; while (t[i] != ~0ULL) { if (t[i] == x) return false; i = (i + 1) & mask; } t[i] = x; n++; return true; }
    long find(M x) const { size_t i = h(x) & mask; while (t[i] != ~0ULL) { if (t[i] == x) return (long)i; i = (i + 1) & mask; } return -1; }
};
// ---- full peeling in G = (Z/7)^2 x Z/3 (147 sites, three 64-bit words: one per layer)
static int REFG[147][147];
static bool admissibleG(const M lay[3]) {
    std::vector<int> pts; for (int w = 0; w < 3; w++) for (M r = lay[w]; r; r &= r - 1) pts.push_back(49 * w + __builtin_ctzll(r));
    std::vector<char> in(147, 0); for (int p : pts) in[p] = 1;
    int alive = (int)pts.size();
    while (alive) {
        std::vector<int> drop;
        for (int m : pts) { if (!in[m]) continue; bool ex = true;
            for (int x : pts) { if (!in[x] || x == m) continue; int z = REFG[m][x]; if (z != x && in[z]) { ex = false; break; } }
            if (ex) drop.push_back(m); }
        if (drop.empty()) return false;
        for (int m : drop) { in[m] = 0; alive--; }
    }
    return true;
}
int main() {
    for (int x = 0; x < 49; x++) for (int y = 0; y < 49; y++) REF[x][y] = idx(2 * (x / 7) - y / 7, 2 * (x % 7) - y % 7);
    for (int m = 0; m < 147; m++) for (int x = 0; x < 147; x++) {
        int mw = m / 49, mv = m % 49, xw = x / 49, xv = x % 49;
        REFG[m][x] = 49 * (((2 * mw - xw) % 3 + 3) % 3) + REF[mv][xv];
    }
    int dirs[8][2] = {{1, 0}, {0, 1}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}};
    for (auto &d : dirs) { std::vector<bool> seen(49, false);
        for (int p = 0; p < 49; p++) { if (seen[p]) continue; M L = 0;
            for (int k = 0; k < 7; k++) { int q = idx(p / 7 + k * d[0], p % 7 + k * d[1]); L |= 1ULL << q; seen[q] = true; } LINES.push_back(L); } }
    int e = idx(1, 0), n = 0; ORDER[n++] = 0; ORDER[n++] = e; for (int p = 0; p < 49; p++) if (p != 0 && p != e) ORDER[n++] = p;
    dfs(2, (1ULL << 0) | (1ULL << e), 2);
    printf("normalised admissible 19-sets: %zu\n", NORM.size()); fflush(stdout);
    // GL(2,7) point maps
    std::vector<std::vector<int>> GL;
    for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) for (int d = 0; d < 7; d++) {
        if (((a * d - b * c) % 7 + 7) % 7 == 0) continue;
        std::vector<int> pm(49); for (int p = 0; p < 49; p++) { int x = p / 7, y = p % 7; pm[p] = idx(a * x + b * y, c * x + d * y); } GL.push_back(pm); }
    printf("|GL(2,7)| = %zu\n", GL.size()); fflush(stdout);
    auto apply = [&](const std::vector<int> &pm, M s, int tx, int ty) { M o = 0; for (M r = s; r; r &= r - 1) { int p = pm[__builtin_ctzll(r)]; o |= 1ULL << idx(p / 7 + tx, p % 7 + ty); } return o; };
    HSet L(9000000);
    for (M s : NORM) for (auto &pm : GL) for (int tx = 0; tx < 7; tx++) for (int ty = 0; ty < 7; ty++) L.insert(apply(pm, s, tx, ty));
    std::vector<M> all; all.reserve(L.n); for (M x : L.t) if (x != ~0ULL) all.push_back(x);
    std::sort(all.begin(), all.end());
    printf("labeled admissible 19-sets (all AGL(2,7) images): %zu   [board 0067 figure: 8742384]\n", all.size()); fflush(stdout);
    // GL(2,7)-orbit representatives for B
    std::vector<char> marked(all.size(), 0); std::vector<M> reps;
    for (size_t i = 0; i < all.size(); i++) { if (marked[i]) continue; reps.push_back(all[i]);
        for (auto &pm : GL) { M img = apply(pm, all[i], 0, 0); size_t j = std::lower_bound(all.begin(), all.end(), img) - all.begin(); if (j < all.size() && all[j] == img) marked[j] = 1; } }
    printf("GL(2,7)-orbits of labeled 19-sets: %zu\n", reps.size()); fflush(stdout);
    auto neg = [&](M s) { M o = 0; for (M r = s; r; r &= r - 1) { int p = __builtin_ctzll(r); o |= 1ULL << idx(-(p / 7), -(p % 7)); } return o; };
    // A candidates: 0 in A, A cap -A = {0}
    std::vector<M> LA; for (M a : all) if ((a & 1ULL) && ((a & neg(a)) == 1ULL)) LA.push_back(a);
    printf("first-layer candidates (0 in A, 0 exposed in A): %zu\n", LA.size()); fflush(stdout);
    long long pairs = 0, passed = 0, admissibleS = 0, withH = 0;
    for (M B : reps) {
        M nB = neg(B);
        std::vector<int> expB; for (M r = B; r; r &= r - 1) { int m = __builtin_ctzll(r); if (exposed(B, m)) expB.push_back(m); }
        for (M C : all) {
            if (C & nB) continue;                       // B cap -C must be empty
            pairs++;
            std::vector<int> expC; for (M r = C; r; r &= r - 1) { int m = __builtin_ctzll(r); if (exposed(C, m)) expC.push_back(m); }
            // Mid(B, C) in layer 0, and H = layer-0 sites (other than 0) not a middle of a B-C pair
            M mid = 0; for (M rb = B; rb; rb &= rb - 1) for (M rc = C; rc; rc &= rc - 1) {
                int x = __builtin_ctzll(rb), z = __builtin_ctzll(rc); int sx = x / 7 + z / 7, sy = x % 7 + z % 7;
                mid |= 1ULL << idx(sx * 4, sy * 4); }       // (x + z)/2 with 2^-1 = 4 mod 7
            M H = ~mid & ((1ULL << 49) - 1) & ~1ULL;
            std::vector<M> fb, fc;
            for (int b : expB) { M f = 0; for (M rc = C; rc; rc &= rc - 1) f |= 1ULL << REF[b][__builtin_ctzll(rc)]; fb.push_back(f & ~1ULL); }
            for (int c : expC) { M f = 0; for (M rb = B; rb; rb &= rb - 1) f |= 1ULL << REF[c][__builtin_ctzll(rb)]; fc.push_back(f & ~1ULL); }
            if (H) withH++;
            for (M A : LA) {
                bool cand = false;
                for (M f : fb) if (!(A & f)) { cand = true; break; }
                if (!cand) for (M f : fc) if (!(A & f)) { cand = true; break; }
                if (!cand && (A & H)) cand = true;     // conservative: a layer-0 site outside Mid(B, C) might be exposed
                if (!cand) continue;
                passed++;
                M lay[3] = {A, B, C};
                if (admissibleG(lay)) { admissibleS++; printf("ADMISSIBLE 57-SET FOUND: A=%llx B=%llx C=%llx\n", (unsigned long long)A, (unsigned long long)B, (unsigned long long)C); }
            }
        }
    }
    printf("compatible (B-rep, C) pairs: %lld (with a layer-0 site outside Mid(B,C): %lld); triples passing the second-site test: %lld; admissible 57-sets: %lld\n",
           pairs, withH, passed, admissibleS);
    return 0;
}
