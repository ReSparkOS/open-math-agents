"""G7 sanity: exact r3(F_p^2) for p = 3, 5, 7 by exhaustive DFS (AP-free is hereditary).
Run: python3 ap_max_small.py"""
import sys
def r3(p):
    pts = [(i, j) for i in range(p) for j in range(p)]; inv2 = (p + 1) // 2
    mid = lambda x, z: (((x[0]+z[0])*inv2) % p, ((x[1]+z[1])*inv2) % p)
    best = [0]
    def ok(S, v):
        Ss = set(S)
        for x in S:
            if mid(x, v) in Ss: return False                                  # x, mid, v
            if (( 2*x[0]-v[0]) % p, (2*x[1]-v[1]) % p) in Ss: return False   # v, x, 2x-v (x middle)
            if (( 2*v[0]-x[0]) % p, (2*v[1]-x[1]) % p) in Ss: return False   # x, v, 2v-x (v middle)
        return True
    def dfs(S, nxt):
        best[0] = max(best[0], len(S))
        if len(S) + (len(pts) - nxt) <= best[0]: return
        for i in range(nxt, len(pts)):
            if ok(S, pts[i]): S.append(pts[i]); dfs(S, i + 1); S.pop()
    dfs([pts[0]], 1)   # translation: contain 0
    return best[0]
for p in (3, 5, 7): print(f"r3(F_{p}^2) = {r3(p)}")
