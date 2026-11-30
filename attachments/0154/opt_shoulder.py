"""Area of the 0152 family as a function of (delta, v) at t = -1/64, with ChatGPT's corner {b <= n <= delta+v/2}
or the sharp corner {n < delta+v/2, b <= n C/(D+2n) - n}; zero roof h for a < 2T, h+v for a >= 2T. Limit trims -> 0."""
import math, numpy as np
from fractions import Fraction as F
base5 = 7/24 - 3/8192            # old part + two full strip sheets, constant along delta at t = -1/64
d, T = 19/96, 29/192
def area(delta, v, sharp=False, M=400_000):
    L = 43/96 + delta; h = 0.25 + delta; D = 0.25 - delta; s = delta + v/2
    sh = (d - T) * v - v * v                                       # shoulder base area (needs v <= (d-T)/2)
    if sharp:
        n = (np.arange(M) + .5) * (s / M); corner = np.clip(n * L / (D + 2 * n) - n, 0, None).sum() * (s / M)
    else:
        corner = s * s / 2
    a = (np.arange(M) + .5) * (L / M)
    roof = np.where(a < 2 * T, h, h + v); lo = roof * (L - a) / (L - a / 2)
    top = np.minimum(np.where(a >= T, h + np.clip(a - T, 0, v), h), L - a)
    zero = np.clip(top - lo, 0, None).sum() * (L / M) / 4
    return base5 + 2 * (sh - corner) / 4 + zero                     # odd sheets over the shoulder minus corner; zero-tag part (shoulder included) in zero
# sanity: 0152 point (delta = v = 1/96, ChatGPT corner) must give 0.294508698
print('0152 point: %.10f (independent check gave 0.2945086985)' % area(1/96, 1/96))
for sharp in (False, True):
    best = max((area(dl, v, sharp, 100_000), dl, v) for dl in np.linspace(0.0, 0.016, 65) for v in np.linspace(0.002, 0.0234, 55))
    th, dl, v = best; th = area(dl, v, sharp)
    print('%s corner: best delta %.5f, v %.5f (v <= 1/64 = %.5f covered by the z3 range: %s): area %.10f, coefficient %.7f' %
          ('sharp' if sharp else 'board', dl, v, 1/64, v <= 1/64, th, 2*math.sqrt(math.log2(1/th))))
