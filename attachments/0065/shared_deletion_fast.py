"""Shared-deletion screen, exact and fast (no solver): can two added sites share ONE deletion?

Admissibility test = peeling (board 0045 deletion order): repeatedly delete a cousin class none of whose points is
the middle of a live triple (two distinct present endpoints); admissible iff everything peels. Each triple is a
counter on its middle, so one peel costs O(#triples); deletions given in advance are simply peeled first.

A net gain from a pair needs cost(x, y) <= 1, hence c(x) <= 1 and c(y) <= 1 (cost is monotone). So:
 1. for every candidate x outside S0, at least `thr` grid steps from every polygon edge: is S0 + x admissible
    (c = 0, a free deep site), and Del1(x) = the old sites d with S0 - d + x admissible;
 2. for every pair x, y with c(x), c(y) <= 1: test S0 - d + {x, y} for d in Del1(x) & Del1(y) (and d = none).
Any success is two deep additions paid by at most one deletion.
usage: shared_deletion_fast.py n thr
"""
import sys, json, time, itertools
from fractions import Fraction as Q
exec(open('analyze_witness.py').read().split("W = json.load")[0])
n = int(sys.argv[1]); thr = float(sys.argv[2]); q = 2 * n; ph = (Q(1, 7), Q(2, 11))
REG = source_regions()
pt = lambda i, j: ((i + ph[0]) / q, (j + ph[1]) / q)
ALL = [(i, j) for i in range(q) for j in range(q)]
S0 = [p for p in ALL if any(inside(R, pt(*p)) for R in REG)]; S0set = set(S0)
COUSIN = '--cousin' in sys.argv     # also measure distance to the polygons translated by the half periods (cousin copies)
SHIFTS = [(0, 0), (Q(1, 2), 0), (0, Q(1, 2)), (Q(1, 2), Q(1, 2))] if COUSIN else [(0, 0)]
def bd(p):
    a, b = pt(*p)
    return min(seg_dist((a - hx + sx, b - hy + sy), Rg[k], Rg[(k + 1) % len(Rg)]) for (hx, hy) in SHIFTS for Rg in REG for k in range(len(Rg)) for sx in (-1, 0, 1) for sy in (-1, 0, 1)) * q
CAND = [p for p in ALL if p not in S0set and bd(p) >= thr]
base = lambda p: (p[0] % n, p[1] % n)

class Peeler:
    """Triples of a fixed point set P; admissible(deleted) peels P minus `deleted`."""
    def __init__(self, P):
        self.P = list(P); self.idx = {p: k for k, p in enumerate(self.P)}
        Pset = set(self.P); self.tri = []                      # (x, y, z) indices, y the middle
        L = self.P
        for ia in range(len(L)):
            a = L[ia]
            for ic in range(ia + 1, len(L)):
                c = L[ic]
                if (a[0] + c[0]) % 2 or (a[1] + c[1]) % 2: continue
                b0 = ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2)
                for di in (0, n):
                    for dj in (0, n):
                        b = ((b0[0] + di) % q, (b0[1] + dj) % q)
                        if b in Pset and b != a and b != c: self.tri.append((ia, self.idx[b], ic))
        self.ends = [[] for _ in self.P]                         # triples in which a point is an endpoint
        for t, (x, y, z) in enumerate(self.tri): self.ends[x].append(t); self.ends[z].append(t)
        self.cls = {}
        for k, p in enumerate(self.P): self.cls.setdefault(base(p), []).append(k)
    def admissible(self, deleted=()):
        present = [True] * len(self.P); alive = [True] * len(self.tri); cnt = [0] * len(self.P)
        for (x, y, z) in self.tri: cnt[y] += 1
        def kill(k):
            present[k] = False
            for t in self.ends[k]:
                if alive[t]:
                    alive[t] = False; y = self.tri[t][1]; cnt[y] -= 1
        for p in deleted: kill(self.idx[p])
        # a middle that is deleted no longer matters: its own count is irrelevant once absent
        classes = {c: [k for k in mem if present[k]] for c, mem in self.cls.items()}
        classes = {c: mem for c, mem in classes.items() if mem}
        stack = [c for c, mem in classes.items() if all(cnt[k] == 0 for k in mem)]
        done = set()
        while stack:
            c = stack.pop()
            if c in done: continue
            mem = classes[c]
            if any(present[k] and cnt[k] > 0 for k in mem): continue
            done.add(c)
            touched = set()
            for k in mem:
                if present[k]:
                    for t in self.ends[k]:
                        if alive[t]: touched.add(self.tri[t][1])
                    kill(k)
            for y in touched:
                if present[y]:
                    cy = base(self.P[y])
                    if cy not in done and all(cnt[j] == 0 for j in classes[cy] if present[j]): stack.append(cy)
        self.last_core = [self.P[k] for c, mem in classes.items() if c not in done for k in mem if present[k]]
        return len(done) == len(classes)

t0 = time.time()
print('q=%d |S0|=%d; candidates outside S0 at >= %.1f grid steps from every polygon edge%s: %d' % (q, len(S0), thr, ' and every cousin-translated edge' if COUSIN else '', len(CAND))); sys.stdout.flush()
assert Peeler(S0).admissible(), 'baseline must be admissible'
c0, del1 = [], {}
for k, x in enumerate(CAND):
    pe = Peeler(S0 + [x])
    if pe.admissible(): c0.append(x); del1[x] = None; continue
    core = [d for d in pe.last_core if d in S0set]      # only a deletion inside the unpeelable core can help (peeling is monotone)
    del1[x] = [d for d in core if pe.admissible([d])]
print('free deep sites (S0 + x admissible with no deletion): %d %s' % (len(c0), c0[:20]))
one = [x for x in CAND if del1[x]]
print('deep sites admitted by a single deletion: %d of %d (%.0fs)' % (len(one), len(CAND), time.time() - t0)); sys.stdout.flush()
hist = {}
for x in one: hist[len(del1[x])] = hist.get(len(del1[x]), 0) + 1
print('  number of single deletions that work, per site:', dict(sorted(hist.items())))
cheap = c0 + one
gains = []; tested = 0
for x, y in itertools.combinations(cheap, 2):
    Dx = set(del1[x]) if del1[x] is not None else None; Dy = set(del1[y]) if del1[y] is not None else None
    pe = None
    if Dx is None and Dy is None:
        # both free alone: they may still conflict together (board 0064); any single repair lies in the joint core
        pe = Peeler(S0 + [x, y])
        opts = [()] if pe.admissible() else [(d,) for d in pe.last_core if d in S0set]
    elif Dx is None: opts = [(d,) for d in Dy]          # y needs a deletion, and any repair of the pair repairs y alone
    elif Dy is None: opts = [(d,) for d in Dx]
    else: opts = [(d,) for d in Dx & Dy]
    if not opts: continue
    if pe is None: pe = Peeler(S0 + [x, y])
    tested += 1
    for D in opts:
        if pe.admissible(D):
            gains.append(dict(x=list(x), y=list(y), deleted=[list(d) for d in D], x_ab=[round(float(v), 4) for v in pt(*x)], y_ab=[round(float(v), 4) for v in pt(*y)],
                              x_dist=round(bd(x), 2), y_dist=round(bd(y), 2), deleted_dist=[round(bd(d), 2) for d in D]))
            break
print('pairs with a shared candidate deletion tested: %d; pairs admitted with at most one deletion: %d (%.0fs)' % (tested, len(gains), time.time() - t0))
for g in gains[:40]: print('  GAIN', g)
json.dump(dict(n=n, q=q, thr=thr, candidates=len(CAND), free=[list(x) for x in c0], single_deletion_sites={str(x): [list(d) for d in del1[x]] for x in one},
               gains=gains), open('shared_fast_n%d_thr%s%s.json' % (n, thr, '_cousin' if COUSIN else ''), 'w'))
print('done in %.0fs' % (time.time() - t0))
