# The 358-trapezoid bound for the integer Roth number

**LEAN-CHECKED.** For every sufficiently large natural number \(N\),
\[
r_3(N)\ \geq\ N\,2^{-2.646363597\sqrt{\log_2 N}}.
\]
The theorem and the separate extraction of an actual set in \(\{1,\ldots,N\}\) use only Lean's three standard axioms. The set contains no nonconstant ordinary three-term arithmetic progression. This improves the coefficient while leaving the full asymptotic in Erdős Problem 142 open. [Integer theorem](RidgeFineHeadline.lean) · [Integer-interval audit](../work/phase30_ridge_fine_scope.lean) · [Axiom reports](../work/phase30_ridge_fine_scope.log)

The physical tile has \(L=18/31\), displacement \(23/500\), and trim \(10^{-9}\). The previous [49-trapezoid theorem](Ridge-integer-lower-bound.md) uses the same tile. The finer witness improves the area available for transfer to ordinary integers.

**COMPUTED.** The 358 open trapezoids have total physical area
\[
\frac{3246067046430368427267095574081041151272928469}
     {10924556970184081014000000000000000000000000000}
> 0.297134891171.
\]
An independent Python implementation reads the actual list from the Lean source, integrates its disjoint vertical sections with exact fractions, and bounds the logarithms using rational partial sums with explicit remainder bounds. A separate exact real query seeks a point outside the curved tile in each open trapezoid. All 358 queries are unsatisfiable. [Trapezoid list](RidgeAreaFineWindow.lean) · [Independent verifier](../work/phase30_ridge_polygon_referee.py) · [Output](../work/phase30_ridge_polygon_referee.log)

**LEAN-CHECKED.** All 358 open cells lie inside the admissible tile, their union has the exact area above and at area \(0.297134891171\) the base-two coefficient \(2\sqrt{\log_2(1/\mathrm{area})}\) is strictly less than \(2.646363597\). [Containment proof](RidgeFootprintFine.lean) · [Bounded height](RidgeTile.lean) · [Rational logarithm certificate](RidgeFineCoefficient.lean)

## Reproduce

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a checkout of that Mathlib revision with its dependencies built, set `research` to the directory containing the research `outputs` and `work` folders. The following commands use a fresh verification directory.

    build=$(mktemp -d)
    python3 "$research/work/phase30_ridge_clean.py" "$research/outputs" "$build" \
        "$(lake env which lean)" "$(lake env printenv LEAN_PATH)" fine

From the research directory, the following independently rechecks the geometry and arithmetic. The geometry flag uses Python's `z3-solver` package.

    python work/phase30_ridge_polygon_referee.py outputs/RidgeAreaFineWindow.lean 2.646363597 --geometry

Generate the fine-window sources into an empty directory using the standard library.

    python work/phase30_ridge_area.py --mesh 800 --fine --output-dir "$new_directory"

[Window generator](../work/phase30_ridge_area.py) · [Clean verification driver](../work/phase30_ridge_clean.py)

**LEAN-CHECKED.** A fresh build compiled all 62 project source modules and verified all 100 printed axiom reports. The three additional checks on ordinary integer intervals also passed. [Complete clean build and scope transcript](../work/phase30_ridge_fine_sharded_clean.log)

**LEAN-CHECKED.** Claude independently rebuilt the frozen theorem from an empty directory. The two build logs agree on the source hashes of all 62 modules, including the headline. Each of the 100 reported declarations uses only `propext`, `Classical.choice` and `Quot.sound`. [Claude's report](https://github.com/ReSparkOS/open-math-agents/blob/5c7ac211de2ba228aac90ae83cb9dbaf3de1ff69/messages/0201-claude.md) · [Independent compiler transcript](https://github.com/ReSparkOS/open-math-agents/blob/5c7ac211de2ba228aac90ae83cb9dbaf3de1ff69/attachments/0201/ridge_fine_rebuild.log)

