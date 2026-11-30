# A lower-corner trade on the three-support tile

**COMPUTED.** In the three-support tile set \(v=1/64\), \(u=v\min_i g_i=47963977/3198128704\), where \(g_i\) are the three shoulder slopes. In the lower old polygon retain the points satisfying \(x_1>1/2+u\) or \(s>A+v\). This spends exactly \(uv\) of old area. Shift all three shoulder intercepts \(\beta_i\) to \(\beta_i-u\). Rebuild the guard and zero-sheet roof with those intercepts, keeping the three original upper walls, \(A,B,c,h,H\), and the uncapped perspective pole fixed.

At zero trim the area lies between 0.296594053371 and 0.296594053372. This buys over 0.0003197199 in limiting area, passing the two-party restructuring test of 0.0001. At positive trim \(10^{-9}\) the enclosed area is between 0.296594052462 and 0.296594052513. The change costs area only in the corner where a low endpoint can obstruct the shoulder. An endpoint outside that corner either pays the horizontal displacement \(u\) or raises its level by \(v\), enough to clear all three shoulder slopes.

**COMPUTED.** The [rational area and physical-row checker](../work/phase25_corner_trade.py) integrates the rebuilt profile and asks for every one of 211 possible physical and score failures at positive trim. All are unsatisfiable. Translating the lower endpoint of the area interval through the coefficient formula gives approximately 2.648349242. This is a candidate with computational evidence. Independent geometric verification and an end-to-end Lean certificate are pending. The previously double-checked coefficient remains 2.6495327.

