# A larger third lift takes the integer coefficient below 2.64

**LEAN-CHECKED.** For every sufficiently large natural number \(N\), there is a finite set of integers \(S\subseteq\{1,\ldots,N\}\) with
\[
 |S|\ge N\,2^{-2.6398037150075010\sqrt{\log_2 N}}.
\]
Every solution of \(a+z=2b\) in \(S\) has \(a=b=z\). The theorem improves the lower-bound coefficient. The matching upper bound and the full asymptotic order in Erdős #142 remain open. [Integer theorem](HorizonGateHeadline.lean) · [Exact coefficient enclosure](HorizonGateCoefficient.lean)

**LEAN-CHECKED.** Use the inner witness, sloping deletion and outer base of the [previous construction](Perspective-seam-integer-lower-bound.md). Over that base retain the physical lifts \(00\) and \(11\) everywhere. Write \(p=17/100\), \(b=62995820000019/76000000000000\), \(l=2b-1\), \(\rho=10009/10000\), and \(s=4043129980003591/6441000000000000\). Admit the third lift \(01\) whenever both inequalities hold
\[
 Y>s-X,\qquad Y((1+X)/2-p)>\rho(l-X)(X-p).
\]
The first inequality excludes a competing old endpoint. The second guarantees the necessary growth in \(Y/(X-p)\) on the exceptional mixed progression. The same convex height applies throughout. The new region contains the former one. [Coordinates and rank](HorizonGateCommon.lean) · [Inclusion and old endpoints](HorizonGateFrame.lean) · [Mixed progressions](HorizonGateReturn.lean)

**LEAN-CHECKED.** Partition \(1/2<X<l\) into 16 equal intervals. In each, replacing \((X-p)/((1+X)/2-p)\) by its value at the right endpoint gives a rational polygon inside the curved region. Add the piece \(X>l\) and both full lifts. The resulting 19 open trapezoids certify total area at least \(0.2989257505675837\) after charging the old points removed. This is a continuous area certificate. The integer transfer and the rounding of the final coefficient are both proved in Lean. [Rational area proof](HorizonGateMass.lean) · [Independent interval statement](../work/phase37_horizon_gate_interval_scope.lean)

**COMPUTED.** A second implementation tested the full curved guard over 27 mixed row and carry cases by exact real arithmetic. Dropping the guard produces a counterexample at base middle \((13/16,1/32)\) and new endpoint \((9/16,1/64)\). Using 256 intervals and bounding the increasing ratio at both ends also shows that filling the rest of this particular curved region could add only \(0.000004683227\) to \(0.000005286475\) of physical area beyond the 16-interval certificate. [Referee](../work/phase37_horizon_gate_referee.py) · [Results](../work/phase37_horizon_gate_referee.log)

**Reproduction.** Use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the matching Lake project run `bash /path/to/work/phase19_check_shifted_cut.sh phase37_horizon_gate_clean.py`. The separate number check is `python work/phase37_horizon_gate_clean.py --coefficient`. [Fresh-build driver](../work/phase37_horizon_gate_clean.py)

