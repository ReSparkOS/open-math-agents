"""U1b check 1: exact arithmetic of the 'joint spike' step of 0366 Case B.
Normalise mu(B1)=1. Facts used (from 0366/0367):
  E f1 = 1, ||f1||_2^2 <= 2^8 s', M = 2^14 s'  =>  ||r1||_1 <= 2^8 s'/M = 2^-6.
  Part of <r1,g2> where g2 <= M' = 2^2 s' is at most M'*||r1||_1 = 2^-4 s'.
Case B threshold: 0366 wrote 2^-5 s'; 0367 corrected it to
  theta(s') = (1-2^-9) s' - s'',  s'' = max(1+2^-9, s'/8).
The step 'f2 > M' must hold on a joint spike set' needs theta > 2^-4 s'.
"""
from fractions import Fraction as Fr
two = Fr(2)
def spp(s): return max(1 + two**-9, s/8)
def theta(s): return (1 - two**-9)*s - spp(s)
leak = lambda s: two**-4 * s          # max mass Case B can put where g2 <= M'
lo = 1 + two**-7
print("0366 threshold 2^-5 s' vs leak 2^-4 s': step valid?", two**-5 > two**-4)
print("theta(1+2^-7) =", float(theta(lo)), ">= 2^-9 ?", theta(lo) >= two**-9)
# crossover on the branch s' <= 16 (s''=1+2^-9): (1-2^-9-2^-4) s' = 1+2^-9
sstar = (1 + two**-9) / (1 - two**-9 - two**-4)
print("crossover s* =", sstar, "=", float(sstar))
for s in [lo, Fr(103,100), Fr(106,100), sstar, Fr(108,100), Fr(2), Fr(16), Fr(17), Fr(1000)]:
    print(f"s'={float(s):10.5f} theta={float(theta(s)):.6f} leak={float(leak(s)):.6f} step_valid={theta(s) > leak(s)}")
# for s'>16: theta = (7/8 - 2^-9) s' > s'/16 always
print("s'>16 branch valid:", (Fr(7,8) - two**-9) > two**-4)
