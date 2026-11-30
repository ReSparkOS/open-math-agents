"""Variant of the flat tile: drop the 3/8 cap so the shoulder line n = 1/4 + a - a0 runs up to the b = 0 edge
(roof U2(a) = min(1/4 + max(0, a - a0), L - a)); everything else as in flat_check. Measures area and reruns the row tests."""
import sys, math
import numpy as np
sys.path.insert(0, '../corner')
import flat_check as fc
CAP = float(sys.argv[2]) if len(sys.argv) > 2 else 9.0
def U2(a):
    a = np.asarray(a, float)
    return np.minimum.reduce([.25 + np.maximum(0, a - fc.a0f), fc.Lf - a, np.full(a.shape, CAP)])
fc.U = U2
fc.Hf = max(fc.Hf, min(CAP, 0.45))
def area_variant():
    oldA = float((fc.F(1, 4) - (fc.A_ - fc.F(1, 2)) ** 2) / 2 + (fc.c_ - 1) / 2 - fc.dl_ ** 2 / 2)
    a0 = 1 / 12 - float(fc.dl_)
    def Ue(x): return np.minimum.reduce([.25 + np.maximum(0, x - a0), fc.Lf - x, np.full(np.shape(x), CAP)])
    m = 4_000_000; x = (np.arange(m) + .5) * (.5 / m)
    I = float(Ue(x).sum() * .5 / m)
    Z = float(np.clip(Ue(x) - Ue(x / 2) * (fc.Lf - x) / (fc.Lf - x / 2), 0, None).sum() * .5 / m)
    tot = oldA + (2 * I + Z) / 4
    return I, Z, tot
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        I, Z, tot = area_variant()
        print('cap %.4f: I %.9f Z %.9f AREA %.10f coefficient %.7f (flat record limit 0.2971318073, 2.6463749)' % (CAP, I, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
    elif mode == 'rows':
        rng = np.random.default_rng(21); k = 300000
        for b, eb in ((None, None), ('shoulder', None), (None, 'shoulder'), ('shoulder', 'shoulder'), ('low', 'shoulder'), ('edge', None)):
            print('mixed', b, eb, fc.mixed(rng, k, b, eb)); sys.stdout.flush()
        print('two_old', fc.two_old(rng, k)); print('three_new', fc.three_new(rng, k))
