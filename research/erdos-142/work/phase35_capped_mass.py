"""Regenerate the 1/220 capped-corner mass and coefficient certificates."""
from fractions import Fraction as F
from pathlib import Path

from phase35_corner_referee import read_cells, lin_integral


OUTPUT = Path(__file__).resolve().parents[1] / "outputs"
X = F(371, 1278)
D = F(1, 220)
R = F(2869, 500000)
ETA = F(1, 10**8)
FLOOR = F(742845587820259, 2500000000000000)


def floor16(x):
    return F((x * 10**16).__floor__(), 10**16)


def generate():
    import re
    old = (OUTPUT / "UpperCornerMass.lean").read_text(encoding="utf-8")
    lower_spec = old.split("def lower :")[1].split("def curves")[0]
    others = [F(v) for v in re.findall(r"\((\d+/\d+)\)", lower_spec)][1:]
    base_text = (OUTPUT / "RetunedRidgeBase.lean").read_text(encoding="utf-8")
    base = F(re.search(r"def area : ℝ := ([\d/]+)", base_text)[1])
    _, cells = read_cells()
    _, r, t, u, m, b, g, p = cells[0]
    l = X + D
    log_arg = (r - l) / (r + l + 2*p)
    log_lo = 2 * sum(log_arg**(2*j+1)/(2*j+1) for j in range(8))
    crop = floor16(lin_integral(t-m, u-b, l, r) + g*log_lo)
    kink = R/2
    new = F(3,4)*((kink-ETA)**2/2 + (D-kink)*(R-ETA-(D+kink)/2))
    assert floor16(base + crop + sum(others) + new) == FLOOR
    old = old.replace("UpperCornerMass", "CappedCornerMass").replace("1/360", "1/220")
    old = old.replace("2497/8520", str(l)).replace("10807974999500052151/197530024999000354151", str(log_arg))
    old = old.replace("2922238830943/10000000000000000", str(crop))
    old = old.replace("92855295485271/312500000000000", str(FLOOR))
    old = old.replace("6249955000081/2160000000000000000", str(new))
    old = old.replace("three disjoint triangular lifts", "three disjoint polygonal lifts")
    i = old.index("private def triangle ")
    j = old.index("def newWitness", i)
    old = old[:i] + """private def leftCell (i j : ℚ) : RationalTrapezoidMass.Cell :=
  ⟨(505/639+1/100000000+i)/2,(505/639+(2869/500000)/2+i)/2,-1,
    (1+505/639+1/100000000+i+j)/2,0,(1+j)/2⟩
private def rightCell (i j : ℚ) : RationalTrapezoidMass.Cell :=
  ⟨(505/639+(2869/500000)/2+i)/2,(505/639+1/220+i)/2,-1,
    (1+505/639+1/100000000+i+j)/2,-2,(1+2*(505/639)+2869/500000+2*i+j)/2⟩
def triangles : List RationalTrapezoidMass.Cell := [
  leftCell 0 0,rightCell 0 0,leftCell 0 1,rightCell 0 1,leftCell 1 0,rightCell 1 0]
""" + old[j:]
    old = old.replace("1/100000000 < w.1+w.2-1-505/639 ∧",
                      "1/100000000 < w.1+w.2-1-505/639 ∧\n"
                      "      (w.1-505/639)+(w.1+w.2-1-505/639)<2869/500000 ∧")
    old = old.replace("rcases hc with rfl|rfl|rfl", "rcases hc with rfl|rfl|rfl|rfl|rfl|rfl")
    old = old.replace("norm_num [triangle]", "norm_num [leftCell,rightCell]")
    i = old.index("  · refine ⟨(2*p.1,2*p.2),0,0")
    j = old.index("theorem measurable_new", i)
    new_proof = ""
    for ix, iy in [(0,0), (0,1), (1,0)]:
        x = "2*p.1" + ("-1" if ix else "")
        y = "2*p.2" + ("-1" if iy else "")
        branch = f"  · refine ⟨({x},{y}),{ix},{iy},?_,?_,?_,?_,?_,by simp,?_⟩\n"
        branch += "    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith\n"
        new_proof += branch*2
    old = old[:i] + new_proof + "\n" + old[j:]
    old = old.replace("⟨w,i,j,hu,_,_,hv,tag,rfl⟩", "⟨w,i,j,hu,_,_,hv,_,tag,rfl⟩")
    (OUTPUT / "CappedCornerMass.lean").write_text(old, encoding="utf-8")

    coef = (OUTPUT / "UpperCornerCoefficient.lean").read_text(encoding="utf-8")
    coef = coef.replace("UpperCornerCoefficient", "CappedCornerCoefficient")
    coef = coef.replace("92855295485271/312500000000000", str(FLOOR))
    coef = coef.replace("14730295485271/170980295485271", str((4*FLOOR-1)/(4*FLOOR+1)))
    coef = coef.replace("2.6463560577280958", "2.6463513257172204")
    coef = coef.replace("2.646356057728096", "2.6463513257172205")
    (OUTPUT / "CappedCornerCoefficient.lean").write_text(coef, encoding="utf-8")
    print("cropped lower mass", crop, "new mass", new, "combined floor", FLOOR)


if __name__ == "__main__":
    generate()
