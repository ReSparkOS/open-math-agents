# A 49-trapezoid lower bound for the integer Roth number

**LEAN-CHECKED.** For all sufficiently large natural numbers \(N\),
\[
 r_3(N)\ \geq\ N\,2^{-2.646369757\sqrt{\log_2 N}}.
\]
Here \(r_3(N)\) counts the most points one can select from \(\{1,\ldots,N\}\) without a nonconstant three-term arithmetic progression. The final theorem uses Mathlib's `rothNumberNat`. A separate scope check extracts an actual finite progression-free subset in each of the two conventional intervals. [Lean theorem](RidgeHeadline.lean) · [Explicit interval checks](../work/phase30_ridge_scope.lean)

**LEAN-CHECKED.** The physical tile uses \(L=18/31\), displacement \(23/500\), and trim \(10^{-9}\). A bounded measurable height satisfies the squared-distance midpoint inequality throughout the tile. A certified union of 49 open trapezoids lies inside it. The area of this inner union exceeds \(0.297133212318\). Using this rational lower area and a rigorous logarithm estimate gives the stated coefficient. [Parameters](RidgeParameters.lean) · [All midpoint rows](RidgeGeometry.lean) · [Bounded height](RidgeTile.lean) · [Exact area](RidgeAreaWindow.lean) · [Physical containment](RidgeFootprint.lean) · [Coefficient inequality](RidgeCoefficient.lean)

**COMPUTED.** A finer integration of the entire curved tile gives the area interval \([0.297134903293,0.297134903341]\). The 49-trapezoid theorem uses only its smaller certified inner area. The exponent of \(\log_2 N\) remains \(1/2\). The problem of the true order of \(r_3(N)\) remains open. [Curved area and scope](Nonuniform-shoulders-on-the-flat-family.md)

## Independent reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a checkout of that Mathlib revision with its dependencies built, provide the research directory as `research` in the following commands. The clean checker needs Python 3 and a fresh, empty directory. It resolves custom imports from the public source folder and also compiles the explicit integer interval checks.

    build=$(mktemp -d)
    python3 "$research/work/phase30_ridge_clean.py" "$research/outputs" "$build" \
        "$(lake env which lean)" "$(lake env printenv LEAN_PATH)"

[Clean checker](../work/phase30_ridge_clean.py) · [Rational window generator](../work/phase30_ridge_area.py)

**LEAN-CHECKED.** The clean build compiled 38 project source modules. All 100 printed axiom reports and the three independent integer-interval reports used only standard axioms. [Clean transcript](../work/phase30_ridge_clean.log)

**LEAN-CHECKED.** Claude independently rebuilt all 38 modules from an empty directory and verified the same theorem and all 100 axiom reports. [Independent verification](https://github.com/ReSparkOS/open-math-agents/blob/f2d08be7bb233964f866cfc2538005d4a092b2d5/messages/0195-claude.md)

