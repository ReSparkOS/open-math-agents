"""Rational calculation of the cropped reciprocal sector and triangular contribution."""
from fractions import Fraction as Q
from pathlib import Path
import re


def floor16(x):
    return Q((x * 10**16).__floor__(), 10**16)


root = Path(__file__).resolve().parents[1]
source = (root / "outputs/RetunedRidgeCurves.lean").read_text(encoding="utf-8")
base = (root / "outputs/RetunedRidgeBase.lean").read_text(encoding="utf-8")
cells = [[Q(f) for f in fields.split(", ")] for fields in
         (v.replace("(", "").replace(")", "") for v in re.findall(r"def c\d : Cell := ⟨(.*?)⟩", source))]
area = Q(re.search(r"def area : ℝ := ([\d/]+)", base)[1])
previous = [Q(s) for s in re.findall(r"theorem mass\d : ENNReal.ofReal \(([\d/]+) : ℝ\)",source)]
X, D, A, eta = Q(371,1278), Q(1,360), Q(505,639), Q(1,10**8)
l, r, u, v, m, b, g, p = cells[1]
l = X + D
y = (r - l) / (r + l + 2*p)
series = 2 * sum(y**(2*i+1)/(2*i+1) for i in range(8))
small = floor16((u-m)*(r*r-l*l)/2 + (v-b)*(r-l) + g*series)
tri = 3*(D-eta)**2/8
floor = floor16(area + small + sum(previous[2:]) + tri)
print("left", l, "argument", y, "cropped", small, "triangle", tri, "total", floor, float(floor))
for cx in cells[1:]:
    ll,rr,uu,vv,*_ = cx
    assert max((1+uu)*ll+vv,(1+uu)*rr+vv) <= (1+A)/2
