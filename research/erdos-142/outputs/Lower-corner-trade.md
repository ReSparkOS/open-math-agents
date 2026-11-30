# A lower-corner trade on the three-support tile

**COMPUTED.** In the three-support tile set \(v=1/64\), \(u=v\min_i g_i=47963977/3198128704\), where \(g_i\) are the three shoulder slopes. In the lower old polygon retain the points satisfying \(x_1>1/2+u\) or \(s>A+v\). This spends exactly \(uv\) of old area. Shift all three shoulder intercepts \(\beta_i\) to \(\beta_i-u\). Rebuild the guard and zero-sheet roof with those intercepts, keeping the three original upper walls, \(A,B,c,h,H\), and the uncapped perspective pole fixed.

At zero trim the area lies between 0.296594053371 and 0.296594053372. This buys over 0.0003197199 in limiting area, passing the two-party restructuring test of 0.0001. At positive trim \(10^{-9}\) the enclosed area is between 0.296594052462 and 0.296594052513. The change costs area only in the corner where a low endpoint can obstruct the shoulder. An endpoint outside that corner either pays the horizontal displacement \(u\) or raises its level by \(v\), enough to clear all three shoulder slopes.

**COMPUTED.** The [rational area and physical-row checker](../work/phase25_corner_trade.py) integrates the rebuilt profile and asks for every one of 211 possible physical and score failures at positive trim. All are unsatisfiable. The coefficient from the full positive-trim tile is approximately 2.648349242. The formal theorem below uses the slightly smaller area of an explicit inner witness.

**LEAN-CHECKED.** For all sufficiently large integers $N$, there is a set of integers in $[1,N]$ with no nonconstant three-term arithmetic progression and cardinality at least $N\,2^{-2.6483597\sqrt{\log_2 N}}$. The [93 rational trapezoids](CornerTradeWindow.lean) have total area between 0.29659122069937 and 0.29659122069938. Lean verifies [their containment in the admissible tile](CornerTradeInner.lean) and the [integer theorem](CornerTradeHeadline.lean). A clean build compiled 38 project modules and a separate file that extracts the actual sets in both integer interval conventions. All 104 axiom reports use only the three standard axioms. [Ordinary interval statement](../work/phase25_corner_integer_scope.lean) · [Build report](../work/phase25_corner_clean.log)

To reproduce the clean build in the pinned Lean 4.33.1 / Mathlib environment, run the following from `research/erdos-142` with its Mathlib project in `MATHLIB_PROJECT`. The build directory must be empty.

```sh
out=$(mktemp -d)
lean=$(cd "$MATHLIB_PROJECT" && lake env which lean)
deps=$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)
python3 work/phase25_corner_clean.py "$PWD/outputs" "$out" "$lean" "$deps"
```

