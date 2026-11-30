"""Finite abelian group Z/m1 x ... x Z/mr (all mi odd), midpoint rows, peeling.
Definitions follow paper/behrend-further.pdf Section 10.1 (Lemma 10.1) and 10.3.
A row is {x, z} with x != z; its middle is y = (x+z)/2 (unique since |G| is odd).
x in F is exposed in F if x is not the midpoint of two distinct points of F.
F is peelable if F can be emptied by repeatedly deleting exposed points."""
import itertools

class Group:
    def __init__(self, mods):
        self.mods = tuple(mods)
        assert all(m % 2 == 1 for m in mods)
        self.elems = list(itertools.product(*[range(m) for m in mods]))
        self.idx = {e: i for i, e in enumerate(self.elems)}
        self.n = len(self.elems)
        inv2 = [pow(2, -1, m) for m in mods]
        self.rows = []  # (x, y, z) with x < z, y = midpoint
        for i in range(self.n):
            for k in range(i + 1, self.n):
                a, c = self.elems[i], self.elems[k]
                y = tuple(((a[t] + c[t]) * inv2[t]) % mods[t] for t in range(len(mods)))
                self.rows.append((i, self.idx[y], k))
        # pairs whose midpoint is y, as bitmasks
        self.mid_pairs = [[] for _ in range(self.n)]
        for (i, j, k) in self.rows:
            self.mid_pairs[j].append((1 << i) | (1 << k))

    def kernel(self, F):
        """F: bitmask. Return bitmask of what remains after peeling (0 iff peelable)."""
        cur = F
        while True:
            rem = 0
            x = cur
            while x:
                b = x & -x
                j = b.bit_length() - 1
                x ^= b
                if not any((pm & cur) == pm for pm in self.mid_pairs[j]):
                    rem |= b
            if rem == 0:
                return cur
            cur &= ~rem

    def peelable(self, F):
        return self.kernel(F) == 0

    def peel_rounds(self, F):
        cur, r = F, 0
        while cur:
            rem = 0
            x = cur
            while x:
                b = x & -x; j = b.bit_length() - 1; x ^= b
                if not any((pm & cur) == pm for pm in self.mid_pairs[j]):
                    rem |= b
            if rem == 0:
                return None
            cur &= ~rem; r += 1
        return r

def mask(points):
    m = 0
    for p in points:
        m |= 1 << p
    return m
