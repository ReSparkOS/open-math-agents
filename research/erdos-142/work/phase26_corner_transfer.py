"""Generate the area transfer and outward-rounded coefficient for a certified corner window.

Run from any directory with either CornerTriangle or CornerOptimal as the argument.
The decimal estimates only select rational endpoints; Lean proves every inequality.
"""
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "outputs"

def decimal_pair(value, places):
    scale = Decimal(1).scaleb(-places)
    start = value.quantize(scale, rounding=ROUND_FLOOR)
    return format(start, "f"), format(start+scale, "f")

def generate(name):
    window = (OUT / f"{name}Window.lean").read_text(encoding="utf8")
    match = re.search(r"^def area : ℝ := (\d+/\d+)$", window, re.MULTILINE)
    if match is None:
        raise ValueError("Expected a literal rational area in the checked window")
    mass = Fraction(match[1])
    with localcontext() as ctx:
        ctx.prec = 80
        area = Decimal(mass.numerator)/Decimal(mass.denominator)
        x = (4*area-1)/(4*area+1)
        log = (4*area).ln()
        c = 2*((1/area).ln()/Decimal(2).ln()).sqrt()
        candidates = (
            *decimal_pair(area, 14), *decimal_pair(log, 13),
            *decimal_pair(x, 15), *decimal_pair(c, 9),
            decimal_pair(c, 7 if name == "CornerTriangle" else 9)[1]
        )
    old_numbers = ("0.29659122069937", "0.29659122069938", "0.1708939116036",
                   "0.1708939116038", "0.08523960673893", "0.08523960673895",
                   "2.648359644", "2.648359645", "2.6483597")
    def convert(content):
        content = content.replace("CornerTrade", name)
        for a,b in zip(old_numbers, candidates, strict=True):
            content = content.replace(a,b)
        return content
    kinds = ("Coefficient", "Headline") if name == "FlatCorner" else ("Coefficient", "Area", "Headline")
    for kind in kinds:
        file = OUT / f"CornerTrade{kind}.lean"
        (OUT / f"{name}{kind}.lean").write_text(convert(file.read_text(encoding="utf8")), encoding="utf8")
    scope = ROOT / "work/phase25_corner_integer_scope.lean"
    (ROOT / "work" / f"{name}_integer_scope.lean").write_text(convert(scope.read_text(encoding="utf8")), encoding="utf8")
    print(name, "witness", candidates[:2], "coefficient", candidates[-3:])

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=("CornerTriangle", "CornerOptimal", "FlatCorner"))
    generate(parser.parse_args().model)

