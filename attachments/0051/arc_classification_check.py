"""Independent check of board 0049 (circle classification at half density), written without reading ChatGPT's checker.

For every even N in the given range and every half-density cell word U (N/2 of the N cells of the circle), sample the
refined sites p_j = (j + 1/2)/(4N), j in Z/4N, and decide whether R = {j : floor(j/4) in U} is admissible:
a real height on R with h(x) + h(z) - 2 h(y) > 0 whenever x + z = 2y (mod 1), x != z, and >= 0 when x = z.
On these sites x + z = 2y (mod 1) is j + l = 2i (mod 4N); cousin classes are {i, i + 2N}.

Decision procedure (exact, no LP): R is admissible iff its cousin classes can be deleted one at a time so that no point
of the class being deleted is the midpoint of two distinct points still present (deletion-order characterization from
board 0045; greedy is complete because deletability only improves as points are removed).

Checks, per N:
  (1) admissible words == rotations/reflections of the semicircle and of E_b = (0, b) u (1/2, 1 - b), b = B/N;
  (2) every word with >= 3 runs is a 'forbidden core': every point of R is the midpoint of two distinct points of R;
  (3) every inadmissible 2-run word has all c_r > 0, where c_r = N |U cap (r/N - U)| (the 0049 dichotomy);
  (4) the explicit height (4N - ((2j + 1) mod 4N))^2, i.e. (8N)^2 (1/2 - alpha)^2, is valid on every canonical E_b and
      on the semicircle (0, 1/2), checked on every midpoint triple with exact integers.
usage: arc_classification_check.py Nmin Nmax
"""
import sys, itertools, time

def runs(word):
    N = len(word)
    return sum(1 for i in range(N) if word[i] and not word[i - 1]) if 0 < sum(word) < N else (1 if sum(word) else 0)

def pairs_for(M):
    """For each y in Z/M, the unordered pairs {x, z}, x != z, with x + z = 2y (mod M)."""
    P = [[] for _ in range(M)]
    for x in range(M):
        for z in range(x + 1, M):
            if (x + z) % 2 == 0:
                b = (x + z) // 2
                for y in (b % M, (b + M // 2) % M):
                    P[y].append((x, z))
    return P

def admissible(Rset, M, P):
    present = set(Rset)
    classes = {}
    for j in Rset: classes.setdefault(j % (M // 2), []).append(j)
    alive = dict(classes)
    while alive:
        for c, mem in list(alive.items()):
            if all(not (x in present and z in present) for y in mem for (x, z) in P[y]):
                for y in mem: present.discard(y)
                del alive[c]; break
        else:
            return False
    return True

def forbidden_core(Rset, P):
    S = set(Rset)
    return all(any(x in S and z in S for (x, z) in P[y]) for y in Rset)

def canon_family(N):
    """All words that are rotations/reflections of the semicircle or of E_B (cells [0, B) u [N/2, N - B))."""
    fam = set(); M = N // 2
    bases = [tuple(1 if i < M else 0 for i in range(N))]
    for B in range(1, M):
        bases.append(tuple(1 if (i < B or M <= i < N - B) else 0 for i in range(N)))
    for w in bases:
        for r in range(N):
            rot = tuple(w[(i - r) % N] for i in range(N)); fam.add(rot)
            fam.add(tuple(rot[(-i - 1) % N] for i in range(N)))
    return fam

def c_values(word):
    N = len(word)
    return [sum(1 for i in range(N) if word[i] and word[(r - 1 - i) % N]) for r in range(N)]

def height_ok(Rset, M):
    h = {j: (M - ((2 * j + 1) % M)) ** 2 for j in Rset}
    S = set(Rset); bad = 0
    for y in Rset:
        for x in Rset:
            z = (2 * y - x) % M
            if z in S and (x, z) != (y, y) and h[x] + h[z] - 2 * h[y] < (1 if x != z else 0): bad += 1
    return bad == 0

Nmin, Nmax = int(sys.argv[1]), int(sys.argv[2])
tot = dict(words=0, admissible=0, forbidden=0)
for N in range(Nmin, Nmax + 1, 2):
    t0 = time.time(); M = 4 * N; P = pairs_for(M); fam = canon_family(N)
    adm = 0; mism = 0; core_fail = 0; dich_fail = 0; nwords = 0
    for occ in itertools.combinations(range(N), N // 2):
        word = tuple(1 if i in occ else 0 for i in range(N)); nwords += 1
        R = [j for j in range(M) if word[j // 4]]
        a = admissible(R, M, P); adm += a
        if a != (word in fam): mism += 1
        k = runs(word)
        if k >= 3 and not forbidden_core(R, P): core_fail += 1
        if k == 2 and not a and min(c_values(word)) == 0: dich_fail += 1
    # explicit height on the canonical representatives (semicircle (0, 1/2) = cells [0, N/2), and every E_B)
    hfail = 0
    for B in range(0, N // 2):
        word = [1 if (i < N // 2) else 0 for i in range(N)] if B == 0 else [1 if (i < B or N // 2 <= i < N - B) else 0 for i in range(N)]
        if not height_ok([j for j in range(M) if word[j // 4]], M): hfail += 1
    tot['words'] += nwords; tot['admissible'] += adm; tot['forbidden'] += nwords - adm
    print('N=%2d words %6d admissible %4d (family %4d) mismatches %d | >=3-run words not a forbidden core: %d | '
          'inadmissible 2-run words with some c_r = 0: %d | explicit height failures: %d  (%.1fs)'
          % (N, nwords, adm, len(fam), mism, core_fail, dich_fail, hfail, time.time() - t0)); sys.stdout.flush()
print('TOTAL', tot)
