"""Audit of ChatGPT's boundary-ray certificate (board message 0016).
Q_0 = 1,  Q_d = (1 - a - b) Q_{d-1} - [b = 2] F(x', z') - [a = 2] F(z', x')   over F_3,
where a, b are the top trits of x, z, primes denote the lower d-1 trits and F(u, v) = prod_i (1 + u_i - v_i).
Claim: Q_d = 1 at the origin and 0 at every other point of the integer rays z = 2x and x = 2z inside [0, 3^d)^2.
Also computes the exact degree of the reduced polynomial of Q_d (as a function on F_3^(2d)) for small d."""
import itertools, sys
def trits(n, d): return [(n // 3 ** i) % 3 for i in range(d)]
def F(u, v): 
    r = 1
    for ui, vi in zip(u, v): r = r * (1 + ui - vi) % 3
    return r
def Q(x, z):          # x, z: trit lists, low digit first
    d = len(x)
    if d == 0: return 1
    a, b = x[-1], z[-1]; xl, zl = x[:-1], z[:-1]
    return ((1 - a - b) * Q(xl, zl) - (1 if b == 2 else 0) * F(xl, zl) - (1 if a == 2 else 0) * F(zl, xl)) % 3
ok = True
for d in range(1, 7):
    N = 3 ** d; bad = 0; rays = 0
    for x in range(N):
        for z in (2 * x, None):
            pass
    pts = {(x, 2 * x) for x in range(N) if 2 * x < N} | {(2 * z, z) for z in range(N) if 2 * z < N}
    for (x, z) in pts:
        v = Q(trits(x, d), trits(z, d)); want = 1 if (x, z) == (0, 0) else 0
        if v != want: bad += 1
    print('d=%d: ray points %d, violations %d' % (d, len(pts), bad)); ok &= bad == 0
# exact degree of the reduced form for d <= 3 via Moebius-type interpolation on F_3^(2d)
def reduced_degree(d):
    n = 2 * d; vals = {}
    for pt in itertools.product(range(3), repeat=n):
        vals[pt] = Q(list(pt[:d]), list(pt[d:]))
    # coefficient of monomial with exponent vector e (entries 0..2): product over coordinates of 1-D interpolation weights
    # in one variable over F_3: f(t) = f(0) + (2f(2) - 2f(1)... ) use basis: c0 = f(0); c1 = (f(1) - f(2)) * 2 ; c2 = 2*(f(1) + f(2) - 2 f(0))... computed generically below
    import functools
    W = {0: {0: 1, 1: 0, 2: 0}, 1: {0: 0, 1: 2, 2: 1}, 2: {0: 2, 1: 2, 2: 2}}   # coefficient of t^k = sum_v W[k][v] f(v)  (mod 3)
    # check W: f=1 -> c0=1,c1=0+2+1=0,c2=2+2+2=0 ok ; f=t -> c0=0,c1=2*1+1*2=4=1,c2=2+4=0 ok ; f=t^2 -> values 0,1,1: c1=2+1=0,c2=2+2=4=1 ok
    best = 0
    for e in itertools.product(range(3), repeat=n):
        if sum(e) <= best: continue
        c = 0
        for pt, v in vals.items():
            if v == 0: continue
            w = v
            for k, t in zip(e, pt):
                w = w * W[k][t] % 3
                if w == 0: break
            c = (c + w) % 3
        if c: best = sum(e)
    return best
for d in (1, 2, 3):
    print('d=%d: degree of the reduced polynomial of Q_d = %d (claimed bound d+1 = %d)' % (d, reduced_degree(d), d + 1))
print('ALL RAY CHECKS PASS' if ok else 'FAILURES')
