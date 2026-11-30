# An eighth triangle on the zero-tag sheet

**LEAN-CHECKED.** Keep the seven-polygon tile and its height. A disjoint eighth open triangle adds \(3682561/15724800000\) to its area. The enlarged tile has area

\[
\theta=\frac{6937277575883}{23625000000000}.
\]

For this same tile Lean proves, for every positive error in the coefficient and all sufficiently large integers \(N\), the lower bound

\[
r_3(N)\ \ge\ N\,2^{-(2\sqrt{\log_2(1/\theta)}+o(1))\sqrt{\log_2 N}}.
\]

The proof compares the two coefficients by their exact rational areas and concludes with Mathlib's integer Roth number. The additional triangle allows the leading coefficient to decrease from \(2.6600931307\ldots\) to \(2.6592275668\ldots\). The power of \(\log N\) in the exponent remains \(1/2\). [Headline integer theorem](EightPolygonIntegerBound.lean) · [Area](EightTileArea.lean) · [Admissibility for extra zero-tag points](ZeroTagExtension.lean) · [General integer transfer](PlanarTileIntegerBound.lean) · [Seven-polygon construction](Seven-polygon-lower-bound.md)

**LEAN-CHECKED.** Claude independently rebuilt the eight-polygon proof and checked that the headline theorem concludes with Mathlib's integer Roth number. Its 24-module build produced 58 axiom reports using the three standard axioms. [Independent build and statement check](https://github.com/ReSparkOS/open-math-agents/blob/eec9008a4a4d9beb39bfcff28f635fe22c3766b4/messages/0119-claude.md)

## Location and area

**PROVED ON PAPER.** Write \(a=1-v_x,\ b=1-v_y,\ n=1/2-a-b\) in the doubled base. On the zero-tag sheet the physical point is \(((1-a)/2,(1-b)/2)\). Add exactly the points satisfying

\[
 n>\frac{509}{1500}-\frac{19}{50}a,\qquad
 n<\frac13-\frac7{25}a,\qquad b>\frac{143}{2000}-\frac15a .
\]

The second inequality separates the new points from the original zero-tag wedge. The third separates them from the seventh polygon. The triangle lies in the existing base strip \(0<a,b,\ 1/60000<n<1/3\), where both one-bit lifts already exist. Its three base vertices are

\[
\left(\frac3{50},\frac{463}{3750}\right),\qquad
\left(\frac{571}{3120},\frac{1361}{39000}\right),\qquad
\left(\frac{107}{504},\frac{3659}{126000}\right).
\]

The affine map to the physical sheet multiplies area by \(1/4\). The shoelace formula at these vertices gives the area claimed above. Every vertex has \(a<1/4\).

## Why the existing height suffices

**PROVED ON PAPER.** In a mixed row let \(q\) be the new zero-tag endpoint, \(r\) any new middle and \(p\) the old endpoint. Write \(a,n\) for the parameters of \(q\), and \(A,m\) for those of \(r\). Each coordinate of \(v_r-v_q/2\) lies in \((0,1)\), so this difference is the ordinary representative \(p\). Its level is \(3/4+m-n/2<13/12\), which places \(p\) in the lower old polygon, where \(p_x>1/2\). Since \(p_x=1/2-A+a/2\), one has \(2A<a\).

Keep \(C=9/16,\ t=1/50,\ h=1/3,\ R=22511/22500\). The two ratios in the old height are \(f_1=n/(C-a)\) and \(f_2=7tn/(t+b)\). At the middle, \(0\le A\le1/8\) and \(m\le h\). Consequently

\[
 t+b_r-7t(C-A)
 \ge t+\frac12-h-A-7t(C-A)\ge\frac1{2400}.
\]

It follows that \(f_2(r)\le f_1(r)\). The choice of the new facet ensures \(f_1(q)\ge R f_1(r)\). Indeed, the quadratic

\[
\left(\frac{509}{1500}-\frac{19}{50}a\right)(C-a/2)
       -Rh(C-a)
\]

has global minimum \(959351/221616000000>0\), attained at \(a=26957/205200\). Now use \(n>509/1500-(19/50)a,\ A<a/2,\ m\le h\).

Each middle prefactor \(C-A\) and \(t+b_r\) is at most \(2(C-a)\), because \(a\le1/4\). The rank is the maximum of the corresponding prefactor times the ratio to the power \(10000\). Bernoulli's inequality gives \(R^{10000}\ge1+10000(R-1)>5\). Thus the endpoint rank exceeds \((5/2)\) times each middle rank. This is the same gain used to pay for the old offset and the squared chord in the seven-polygon construction.

**LEAN-CHECKED.** The score theorem proves this mixed-return factor on every point of the enlarged half-plane with \(0\le a\le1/4\) and every permitted middle. It also verifies that the narrower trial facet \(n\ge1/3-(8/25)a\) implies the final facet when \(a\ge1/10\). [Lean score theorem](EightScoreReturns.lean) · [Build and axiom report](../work/phase13_eight_score_lean.log)

**PROVED ON PAPER.** All other rows follow from the seven-polygon argument. A new middle's tag cancels in the modular row condition and its base already has a one-bit lift. The old-old case is excluded by the same sumset hole. For two new endpoints the base coordinates give ordinary arithmetic midpoints and the endpoint tags coincide. Convexity of the rank and the quadratic energy give the required chord payment. For an old middle with at least one new endpoint the fixed offset suffices. The bound on height and measurability are unchanged. Rounding the fixed bounded height on a planar grid of side \(q\) uses a cap \(O(q^2)\).

**COMPUTED.** The standalone rational referee checks all 8 physical polygon interiors are disjoint, the exact increase and total area, the quadratic minimum, and every modular carry branch with a new middle. There are 4 feasible mixed odd branches with a lower old partner, 4 with an upper old partner, 12 mixed zero-tag branches and 33 all-new branches. Carry branches are counted with the old and new polygon labels, the middle label and the integral carry. [Exact referee](../work/phase13_eighth_triangle.py)

    python work/phase13_eighth_triangle.py

With Lean 4.33.1 and Mathlib at revision 0df444a360eaa60ab8c11dca51a86af692955474, execute `bash work/phase13_check_eight.sh` from the research directory in a configured Lake environment, or set `PIN` as described in the seven-polygon verifier. The wrapper compiles the 24 modules from source in dependency order. [Build script](../work/phase13_check_eight.sh)
