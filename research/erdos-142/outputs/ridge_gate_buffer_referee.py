"""Exact real-arithmetic checks for the cube-root shoulder repair.

Run beside ridge_corner_gain_referee.py with z3-solver installed.
"""
from pathlib import Path
import runpy
import z3

prior = runpy.run_path(str(Path(__file__).with_name("ridge_corner_gain_referee.py")))
Q, L, h = (prior[name] for name in ("Q", "L", "h"))
a, e = prior["az"], prior["e"]
roof = prior["roof"](a/2)
r0 = h/L
R, z, y, w, am = z3.Reals("R z y w am2")
base = [0 < e, e <= Q("1/100000000"), 0 < a, a < Q("1/2"),
        R*(L-a/2) == roof, R < z, z < 1]
count = 0

def check(name, assumptions, claim):
    global count
    solver = z3.SolverFor("QF_NRA")
    solver.add(*assumptions, z3.Not(claim))
    result = solver.check()
    if result != z3.unsat:
        raise AssertionError((name, result, solver.model() if result == z3.sat else solver.reason_unknown()))
    count += 1

check("normalized shoulder", base, z3.And(r0 <= R, R-r0 <= 3*a))
up, um, u0 = z3.Reals("up um u0")
radial = [*base, 0 < am, 2*am < a, up*(L-a) == 1, um*(L-am) == 1, u0*L == 1]
check("radial tilt", radial, z3.And(up-um >= a/2, up-u0 >= a/2, up-u0 <= 24*a))

# Independent identities for g=1-cuberoot(1-r). Eliminate ratios so these
# tests apply at the open edges as well as in the interior.
C, Z, Y = z3.Reals("C Z Y")
check("secant from shoulder origin",
      [C**3 == 1-r0, Z**3 == 1-z, 0 <= Z, Z <= C],
      C-Z <= 3*(z-r0))
check("one third slope",
      [0 <= Z, Z <= Y, Y <= 1], 3*(Y-Z) >= Y**3-Z**3)

g, sy, sz, start = z3.Reals("excess sy sz origin")
gap = sz-z3.If(start <= sy, sy, start)
shoulder = [0 < w, w <= 1, 0 < a, 0 <= g, w <= a+g,
            sz-sy >= g/3+w*a/2, sz-start >= g/3+w*a/2,
            sz-start <= 3*(3*a+g)+24*w*a, w <= Q("1/100000")]
check("buffer relative increment", shoulder, 99*gap >= w*(w+sz-start))
check("activation below one sixteenth impossible",
      [0<=Y, Y**3>=1-Q("1/16"), w<=Q("1/100000")],
      1-Y+13*w < Q("1/10"))
check("endpoint activation", [0 <= Z, Z**3 <= 1-Q("1/3")], 1-Z >= Q("1/9"))
print(f"PASS: {count} additional universal geometry and buffer queries UNSAT.")
