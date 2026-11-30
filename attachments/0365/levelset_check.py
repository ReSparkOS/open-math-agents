"""G7 steps 4-7: rank weights, the product D^k, level sets, Chebyshev count, odd n.
 (1) weight lemma: for ranks rx, ry, rz in [0, b-1] with max(rx, rz) > ry,
     w = 2^r - 1 gives w(x)+w(z) >= 2w(y)+1 (exhaustive, b <= 24)
 (2) for peelable D in (Z/p)^2 (from peel_max.c, and an EHPS grid set) build h by
     peeling, w = 2^rank - 1, then for small k: exact distribution of W on D^k,
     largest level set, brute-force check that it is progression-free in F_p^{2k},
     the Chebyshev claim (>= 3/4 of D^k within the open interval of length 2U sqrt k
     around the mean) and the bound (3/4) b^k / (1 + 2U sqrt k).
 (3) odd n: level set x {0} in F_p^{2k+1} is progression-free.
Run: python3 levelset_check.py"""
import itertools, math
from collections import Counter
# (1)
bad = 0
for b in range(1, 25):
    for rx in range(b):
        for ry in range(b):
            for rz in range(b):
                if max(rx, rz) > ry and (2**rx - 1) + (2**rz - 1) < 2*(2**ry - 1) + 1: bad += 1
print("(1) weight lemma failures for b <= 24:", bad)
def mid(p, x, z): return tuple(((a + c) * (p + 1) // 2) % p for a, c in zip(x, z))
def peel_h(p, D):
    S = set(D); order = []
    while S:
        e = next(y for y in sorted(S) if not any(mid(p, x, z) == y for x in S for z in S if x != z))
        order.append(e); S.remove(e)
    return {v: 2**(len(order) - i) for i, v in enumerate(order)}   # removed first = largest h
def ap_free(p, A):
    A = set(A); L = list(A)
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            if mid(p, L[i], L[j]) in A: return False
    return True
cases = [(3, [(0,0),(0,1),(1,0),(1,1)], "largest peelable, |D|=4"),
         (5, [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,3),(3,2)], "largest peelable, |D|=10"),
         (5, [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)], "8 points (= b_5) of the 10")]
known = {(3,2):4, (3,4):20, (3,6):112, (5,2):6}   # 4, 6: ap_max_small.py; 20, 112: literature (cap sets)
for p, D, name in cases:
    h = peel_h(p, D)
    # check h(x)+h(z) > 2h(y) on all nontrivial rows of D
    Ds = set(D)
    assert all(h[x] + h[z] > 2*h[mid(p,x,z)] for x in D for z in D if x != z and mid(p,x,z) in Ds)
    vals = sorted(set(h.values())); rank = {v: vals.index(h[v]) for v in D}
    b = len(D); w = {v: 2**rank[v] - 1 for v in D}; U = 2**(b-1) - 1
    print(f"\n(2) p={p}, {name}: U={U}")
    for k in (1, 2, 3):
        if p**(2*k) > 5**6: break
        dist = Counter()
        for t in itertools.product(D, repeat=k): dist[sum(w[v] for v in t)] += 1
        tot = b**k; mean = sum(l*c for l, c in dist.items())/tot
        var = sum((l-mean)**2*c for l, c in dist.items())/tot
        inside = sum(c for l, c in dist.items() if abs(l - mean) < U*math.sqrt(k))
        lbest, cbest = max(dist.items(), key=lambda t: t[1])
        A = [sum(t, ()) for t in itertools.product(D, repeat=k) if sum(w[v] for v in t) == lbest]
        free = ap_free(p, A)
        bound = 0.75*tot/(1 + 2*U*math.sqrt(k))
        kn = known.get((p, 2*k))
        print(f"  n={2*k}: var={var:.1f} <= kU^2/4={k*U*U/4:.1f}: {var <= k*U*U/4}; inside fraction {inside/tot:.3f} >= 3/4: {inside/tot >= 0.75}; "
              f"largest level set {cbest} (AP-free: {free}) >= bound {bound:.3f}: {cbest >= bound}; known r3(F_{p}^{2*k}) = {kn}")
        A0 = [a + (0,) for a in A]
        print(f"  n={2*k+1}: level set x {{0}} AP-free: {ap_free(p, A0)}")
