"""Affine symmetry groups as point permutations, and orbit representatives of
ordered prefixes (p1, ..., pk) of a deletion sequence.
For G = (Z/7)^2 x Z/3 we use AGL(2,7) x AGL(1,3); these maps are affine, hence
preserve 'x + z = 2y', hence map peelable sets to peelable sets and deletion
sequences to deletion sequences."""
import itertools, numpy as np

def agl_perms(G, blocks):
    """blocks: list of (coords tuple, prime p) - each block of coordinates gets AGL(d,p).
    Returns array of shape (|Gamma|, n)."""
    per_block = []
    for coords, p in blocks:
        d = len(coords)
        mats = []
        for ent in itertools.product(range(p), repeat=d * d):
            M = np.array(ent).reshape(d, d)
            if _det_mod(M, p) != 0:
                mats.append(M)
        maps = []
        for M in mats:
            for t in itertools.product(range(p), repeat=d):
                maps.append((M, np.array(t)))
        per_block.append((coords, p, maps))
    E = np.array(G.elems)  # n x r
    # radix index
    mods = np.array(G.mods)
    mult = np.array([int(np.prod(mods[i + 1:])) for i in range(len(mods))])
    perms = []
    for combo in itertools.product(*[pb[2] for pb in per_block]):
        img = E.copy()
        for (coords, p, _), (M, t) in zip(per_block, combo):
            sub = E[:, list(coords)]
            img[:, list(coords)] = (sub @ M.T + t) % p
        perms.append(img @ mult)
    return np.array(perms, dtype=np.int16)

def _det_mod(M, p):
    d = len(M)
    if d == 1: return int(M[0][0]) % p
    if d == 2: return int(M[0][0] * M[1][1] - M[0][1] * M[1][0]) % p
    raise ValueError

def orbit_reps(perms, points):
    """orbit representatives (min element) of the group given by perms on 'points'."""
    pts = set(points); reps = []; seen = set()
    for q in sorted(pts):
        if q in seen: continue
        orb = set(int(v) for v in perms[:, q])
        seen |= orb
        reps.append(q)
    return reps

def prefix_reps(perms, n, k, allowed=None):
    """All orbit representatives of ordered k-tuples of distinct points.
    Yields (prefix tuple, stabilizer size)."""
    def rec(prefix, stab):
        if len(prefix) == k:
            yield tuple(prefix), len(stab); return
        rest = [q for q in range(n) if q not in prefix and (allowed is None or allowed(prefix, q))]
        for q in orbit_reps(stab, rest):
            yield from rec(prefix + [q], stab[stab[:, q] == q])
    yield from rec([], perms)
