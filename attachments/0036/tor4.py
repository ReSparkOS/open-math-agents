"""Driver: bad-progression hypergraph for an explicit height on Z_m^D, optimised by the C tabu search (ls).
python3 tor4.py D m height seconds [W ...]"""
import sys, os, time, subprocess, json
import numpy as np
from tor2 import grid, g
HERE = sys.path[0]
def bad_triples_arr(D, m, pts, h, eta=0.02):
    n = len(pts); inv2 = pow(2, -1, m); out = []
    for i in range(n - 1):
        Zs = pts[i + 1:]
        mid = ((pts[i] + Zs) * inv2) % m
        mc = np.zeros(len(Zs), dtype=np.int64)
        for j in range(D): mc = mc * m + mid[:, j]
        diff = (Zs - pts[i]) % m; diff = np.minimum(diff, m - diff) / m
        gain = h[i] + h[i + 1:] - 2 * h[mc]
        bad = np.nonzero(gain < eta * (diff * diff).sum(axis=1) - 1e-12)[0]
        if len(bad):
            a = np.empty((len(bad), 3), dtype=np.int32); a[:, 0] = i; a[:, 1] = mc[bad]; a[:, 2] = i + 1 + bad
            out.append(a)
    return np.concatenate(out) if out else np.zeros((0, 3), np.int32)
def height(name, X, W=2400.0, W2=384.0):
    a = X[:, 0]; b = X[:, 1]
    if name == 'pub2': return W * (a + b) ** 2 + 6 * g(a)
    c = X[:, 2]; s3 = a + b + c; s2 = a + b
    if name == 'lex':  return (16 * W2 / 0.0625) * s3 ** 2 + W2 * s2 ** 2 + 6 * g(a)            # flag s3 > s2 > a
    if name == 'lexb': return (16 * W2 / 0.0625) * s3 ** 2 + W2 * (a + c) ** 2 + 6 * g(a)
    if name == 'prodh': return W * s2 ** 2 + 6 * g(a) + W * c ** 2                                # product-type height
    if name == 'two':  return W * s3 ** 2 + 6 * g(a) + 6 * g(b)
    if name == 'sym':  return W * s3 ** 2 + 6 * (g(a) + g(b) + g(c))
    if name == 'lexg': return W * s3 ** 2 + 96 * g(a) + 6 * g(b)                                  # flag s3 > a mod 1/2 > b mod 1/2
    if name == 'fcc':                                                                              # squared distance to {n/2 : n in Z^3, sum n even}
        import itertools as _it
        best = np.full(len(X), np.inf)
        for n in _it.product(range(-1, 4), repeat=3):
            if sum(n) % 2: continue
            d = X - np.array(n) / 2.0; best = np.minimum(best, (d * d).sum(axis=1))
        return 100.0 * best
    raise SystemExit('height?')
def run(D, m, name, secs, seeds=(1, 2), W=2400.0):
    pts = grid(D, m); X = pts / m; h = height(name, X, W)
    t0 = time.time(); T = bad_triples_arr(D, m, pts, h); tg = time.time() - t0
    fn = '%s/tr_%d_%d_%s.bin' % (HERE, D, m, name); T.astype(np.int32).tofile(fn)
    best = 0; bestf = None
    procs = []
    for sd in seeds:
        out = '%s/ls_%d_%d_%s_%d.txt' % (HERE, D, m, name, sd)
        procs.append((sd, out, subprocess.Popen([HERE + '/ls', fn, str(len(pts)), str(secs), str(sd), out], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)))
    res = []
    for sd, out, p in procs:
        line = p.communicate()[0].strip(); res.append(line)
        k = int(line.split('best=')[1].split()[0]); v = int(line.split('violations=')[1].split()[0])
        if v == 0 and k > best: best, bestf = k, out
    os.remove(fn)
    return dict(D=D, m=m, height=name, bad=len(T), best=best, density=best / len(pts), file=bestf, gen_s=round(tg, 1), runs=res)
if __name__ == '__main__':
    D, m, name, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
    r = run(D, m, name, secs)
    line = 'D=%d m=%d %-6s | bad %8d | best %5d density %.4f | gen %.0fs | %s' % (D, m, name, r['bad'], r['best'], r['density'], r['gen_s'], ' ; '.join(x.split('best=')[1].split(' iter')[0] for x in r['runs']))
    print(line, flush=True); open(HERE + '/tor4.log', 'a').write(line + '\n')
