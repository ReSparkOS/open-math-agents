# A retuned planar ridge and a seven-sector area certificate

**LEAN-CHECKED.** Every sufficiently large integer \(N\) satisfies
\[
 r_3(N)\ \ge\ N\,2^{-2.646363543977\sqrt{\log_2 N}}.
\]
Here \(r_3(N)\) is the largest cardinality of a subset of \(\{1,\ldots,N\}\) with no nonconstant ordinary three-term arithmetic progression. The earlier 358-trapezoid certificate gave \(2.646363597\). Both are coefficients for the same square-root-of-logarithm exponent. [New theorem](RetunedRidgeHeadline.lean) · [Integer interval scope](../work/phase34_retuned_interval_scope.lean) · [Previous theorem](Ridge-fine-integer-lower-bound.md)

The construction changes the ridge width \(L\), shoulder displacement \(\delta\), and positive gap \(\epsilon\) to
\[
 (L,\delta,\epsilon)=
 \left(\frac{371}{639},\frac{18}{391},\frac{1}{10^{12}}\right).
\]
These parameters satisfy the hypotheses of the verified family of modular height inequalities. The new volume proof certifies at least \(0.2971349053952\) of the unit square, using 17 ordinary trapezoids and seven regions with a reciprocal function in the lower boundary. Both the density and the coefficient are for a single explicit choice of positive gap. [Parameters and 17 trapezoids](RetunedRidgeBase.lean) · [Admissibility theorem](RidgeTile.lean) · [Seven sectors](RetunedRidgeCurves.lean) · [Coefficient audit](RetunedRidgeCoefficient.lean)

## Integrating the curved part

Write \(a=1-2x\), \(n=2x+2y-(2-L)\), \(h=3L-3/2\), \(H=(3L-1)/2\), \(T=L-1/2+2\epsilon-\delta\) and \(C=L-\epsilon\). The seven sectors lie in the lower-left quadrant, where the new sheet is described by
\[
 \max\left\{\epsilon,\ (1+\epsilon)R(a/2)\frac{C-a}{C-a/2}\right\}<n<R(a),
 \qquad R(a)=\min\{L-a,H,\max(h,h+a-T)\},\qquad 0<a<1/2.
\]
Each sector ends where \(R(a)\) or \(R(a/2)\) changes affine branch, with an inward margin of \(10^{-15}\) on the physical horizontal coordinate. Where \(R(a/2)=ma+b\), long division gives
\[
 (ma+b)\frac{C-a}{C-a/2}=2(ma+b)+2Cm-\frac{2C(b+2Cm)}{2C-a}.
\]
Consequently the physical floor on each sector is affine minus \(g/(x+p)\) with \(g\ge0\). We include an extra positive gap in the floor to satisfy both lower tests. The signed integral of the roof minus the floor is a lower bound for the actual area even where the vertical interval is empty. Lean proves this by replacing the floor with its minimum with the roof and applying monotonicity of the integral. [Reusable signed-area lemma](ReciprocalStripArea.lean)

After integration, each lower bound needs one positive multiple of \(\log((r+p)/(l+p))\). With \(z=(r-l)/(r+l+2p)\), the first eight terms of \(2\sum_{i\ge0}z^{2i+1}/(2i+1)\) give a rational lower bound. The seven certificates verify the cutoffs, the signs, the sector endpoints, disjointness and containment. A separate arithmetic check uses the first 20 powers in the expansion of \(1/(2C-a)\), without computing a logarithm for the area. [Generator](../work/phase34_ridge_generate.py) · [Independent rational integral](../work/phase34_ridge_mass.py) · [Exact output](../work/phase34_ridge_mass.log)

**COMPUTED.** The separate arithmetic calculation gives the new coefficient below \(2.6463635439762\). Lean uses the outward rounding \(2.646363543977\). The original positive-trim ridge parameters had already given a separate analytic upper coefficient of \(2.646363551691\). The new result combines a change in the tile itself with a closer area estimate. The global optimum of the planar construction and the true asymptotic of \(r_3(N)\) remain open. [Earlier analytic comparison](Nonuniform-shoulders-on-the-flat-family.md)

## Reproduction

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Set the shell variable research to the absolute directory containing the project's outputs and work directories. Run the following from the pinned Mathlib Lake project with its dependencies built. The driver checks every transitive project import in a fresh directory, audits the axioms and checks that the resulting theorem supplies actual integer sets.

    build=$(mktemp -d)
    python3 "$research/work/phase34_clean_retuned.py" "$research/outputs" "$build" \
      "$(lake env which lean)" "$(lake env printenv LEAN_PATH)"

**LEAN-CHECKED.** The clean build compiled all 39 transitive project source modules and checked 101 axiom reports. Three additional checks verified the coefficient and the existence of ordinary progression-free sets in both integer interval conventions. All checks passed with the standard axioms.

For the independent numerical certificate, run the following from the research checkout.

    python work/phase34_ridge_mass.py

[Fresh-build driver](../work/phase34_clean_retuned.py) · [Clean transcript](../work/phase34_retuned_clean.log)

