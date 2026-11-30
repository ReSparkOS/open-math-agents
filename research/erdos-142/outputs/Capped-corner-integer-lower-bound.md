# A clipped corner improves the integer coefficient

**LEAN-CHECKED.** For every sufficiently large $N$, there is a subset of $\{1,\ldots,N\}$ of size at least
$$
N\,2^{-2.6463513257172205\sqrt{\log_2 N}}
$$
with no nonconstant three-term arithmetic progression. The previous retuned ridge gave $2.646363543977$, and the narrower triangular addition gave $2.646356057728096$. [Integer theorem](CappedCornerHeadline.lean) · [Explicit ordinary integer set](../work/phase35_capped_interval_scope.lean) · [First triangle](Upper-corner-integer-lower-bound.md)

**LEAN-CHECKED.** Keep the old affine cells and trim the left end of the old zero-tag sector at physical $x>371/1278+1/220$. Put $A=505/639$, $s=w_1-A$, and $v=w_1+w_2-1-A$ on the doubled torus. On each of the three tags $00,01,10$ offer the shape
$$
10^{-8}<v<s<1/220,\qquad s+v<2869/500000.
$$
The last cut allows the shape to reach farther into the available region. Its three lifts add exactly $54595441140363/9680000000000000000$ in area. The combined area floor, after charging the crop, is **0.2971382351281036**. The kernel verifies every old–old exclusion, the factor-two level gain on mixed returns, ordinary midpoint and endpoint-tag rules on all-new rows, and the fixed bounded height. [Area certificate](CappedCornerMass.lean) · [Cell exclusions](CappedCornerCells.lean) · [Membership](CappedCornerHull.lean) · [Level and chord](CappedCornerFrame.lean) · [Transfer](TopPatchTransfer.lean) · [Coefficient enclosure](CappedCornerCoefficient.lean)

**COMPUTED.** A separate implementation reads the previous ridge cells from their Lean declarations and checks the candidate against its exact curved boundary. All 61 counterexample queries are unsatisfiable. The common sign of the returns, the area trim, and the three tag contributions are checked separately. [Independent referee](../work/phase35_capped_referee.py) · [Exact nonlinear transcript](../work/phase35_capped_referee_nonlinear.log)

## Reproduction

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. From the pinned Lake project, with the research directory specified in the shell variable research, run:

```sh
bash "$research/work/phase19_check_shifted_cut.sh" phase35_capped_clean.py
python "$research/work/phase35_capped_referee.py" --area-only
python "$research/work/phase35_capped_referee.py" --exact
```

The first command rebuilds all project modules from source and checks the theorem against ordinary integer subsets. The second uses only Python's standard library. The third also requires the Python Z3 interface. The full asymptotic of $r_3(N)$ remains open.
