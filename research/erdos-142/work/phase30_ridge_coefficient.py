"""Build a Lean proof that a rational density clears its calculated nine-place coefficient.
Decimal arithmetic proposes bounds; Lean independently checks all of them.
"""
from argparse import ArgumentParser
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path

def generate(floor_text, destination, places):
    mass=Fraction(floor_text)
    if not Fraction(1,4)<mass<Fraction(1,2):
        raise ValueError("The log(4 * area) series here is tuned for densities in (1/4,1/2)")
    with localcontext() as ctx:
        ctx.prec=80
        a=Decimal(mass.numerator)/Decimal(mass.denominator)
        x=(4*a-1)/(4*a+1)
        phase=x.quantize(Decimal("1e-16"),rounding=ROUND_FLOOR)-Decimal("1e-16")
        c=2*((1/a).ln()/Decimal(2).ln()).sqrt()
        unit=Decimal(1).scaleb(-places)
        bound=c.quantize(unit,rounding=ROUND_FLOOR)+unit
    src="""import ShiftedCutConstant

/-! Conversion of a certified lower area to an explicit integer coefficient. -/
namespace RidgeCoefficient
open Real
open private log_two_bounds from ShiftedCutConstant
noncomputable section

def areaFloor : ℝ := @AREA@
def bound : ℝ := @COEFFICIENT@

theorem coefficient_lt : SevenCoefficient.coefficient areaFloor < bound := by
  let x : ℝ := @PHASE@
  have tail := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 7
  have monotone : log ((1+x)/(1-x)) < log (4*areaFloor) :=
    log_lt_log (by norm_num [x]) (by norm_num [x,areaFloor])
  norm_num [x,Finset.sum_range_succ] at tail monotone
  have lp : 0 < log 2 := log_pos (by norm_num)
  have iden : log (1/areaFloor) = 2*log 2-log (4*areaFloor) := by
    have ap : 0 < areaFloor := by norm_num [areaFloor]
    rw [one_div,log_inv,log_mul (by norm_num) ap.ne',show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hi : logb 2 (1/areaFloor) < (bound/2)^2 := by
    rw [logb,div_lt_iff₀ lp,iden]
    dsimp [bound]
    linarith only [log_two_bounds.2,tail,monotone]
  have nonneg : 0 ≤ logb 2 (1/areaFloor) :=
    (logb_pos (by norm_num) (by norm_num [areaFloor])).le
  have sq := sq_sqrt nonneg
  have pos := sqrt_nonneg (logb 2 (1/areaFloor))
  unfold SevenCoefficient.coefficient
  dsimp [bound] at hi ⊢
  nlinarith only [hi,sq,pos]

#print axioms coefficient_lt
end
end RidgeCoefficient
"""
    destination.write_text(src.replace("RidgeCoefficient",destination.stem).replace("@AREA@",str(mass)).replace("@COEFFICIENT@",format(bound,"f")).replace("@PHASE@",format(phase,"f")),encoding="utf8")
    print("area floor",mass,"coefficient upper",bound)

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("area")
    p.add_argument("--output",type=Path,default=Path("outputs/RidgeCoefficient.lean"))
    p.add_argument("--places",type=int,choices=range(1,11),default=9)
    args=p.parse_args()
    generate(args.area,args.output,args.places)

