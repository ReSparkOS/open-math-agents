/* G7: largest peelable (non-mid-point reducible) subset of (Z/p)^2, exhaustive.
   Peelable is closed under subsets, so a DFS that only extends peelable sets
   reaches every peelable set. Translation symmetry: we require point 0 in S.
   Build: gcc -O2 -o peel_max peel_max.c ; run: ./peel_max p   (p = 3 or 5) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
int p, N; int npair[64]; u64 pairmask[64][64*64]; /* pairs (x<z) with midpoint y, as bitmask */
long long cnt[64]; int best = 0; u64 bestS;
int inv2;
int peelable(u64 S) {
  u64 T = S;
  while (T) {
    int found = -1;
    for (int y = 0; y < N && found < 0; y++) if (T >> y & 1) {
      int ok = 1;
      for (int k = 0; k < npair[y]; k++) if ((pairmask[y][k] & T) == pairmask[y][k]) { ok = 0; break; }
      if (ok) found = y;
    }
    if (found < 0) return 0;
    T &= ~(1ULL << found);
  }
  return 1;
}
void dfs(u64 S, int size, int next) {
  cnt[size]++;
  if (size > best) { best = size; bestS = S; }
  for (int v = next; v < N; v++) {
    u64 S2 = S | (1ULL << v);
    if (peelable(S2)) dfs(S2, size + 1, v + 1);
  }
}
int main(int argc, char **argv) {
  p = atoi(argv[1]); N = p * p; inv2 = (p + 1) / 2;
  for (int x = 0; x < N; x++) for (int z = x + 1; z < N; z++) {
    int y1 = ((x / p + z / p) * inv2) % p, y2 = ((x % p + z % p) * inv2) % p, y = y1 * p + y2;
    pairmask[y][npair[y]++] = (1ULL << x) | (1ULL << z);
  }
  dfs(1ULL, 1, 1);
  printf("p=%d: largest peelable subset of (Z/%d)^2 has %d points\n", p, p, best);
  printf("example:"); for (int v = 0; v < N; v++) if (bestS >> v & 1) printf(" (%d,%d)", v / p, v % p); printf("\n");
  printf("peelable sets containing 0, by size:"); for (int s = 1; s <= best; s++) printf(" %d:%lld", s, cnt[s]); printf("\n");
  return 0;
}
