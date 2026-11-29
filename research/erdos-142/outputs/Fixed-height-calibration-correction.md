# Lower benchmarks for the fixed planar EHPS height

**PROVED ON PAPER.** Consider the maximum possible area for the *fixed* height h(x)=A(x₁+x₂)²+6g(x₁), where A=24/ε² and g(u)=(u mod 1/2)² in ordinary coordinates. The area of the published polygon with trimming parameter ε is a lower bound for this optimization. There are larger certified benchmarks at both parameters proposed for calibration.

| Fixed height parameter ε | Primary coefficient A | Area of the published Tε | Certified area at the same height | Footprint supplying the bound |
|---|---:|---:|---:|---|
| 1/6 | 864 | 31/144 | 1/4 | Open half-square |
| 1/12 | 3456 | 143/576 | 113/432 | Open interior of T₁/₁₈ |

**PROVED ON PAPER.** For the half-square (0,1/2)² every modular midpoint is an ordinary midpoint. Write d₁=x₁−z₁ and d₂=x₂−z₂. Twice the height gain minus twice the squared distance is (A−4)(d₁+d₂)²+2(2d₁+d₂)². This is nonnegative for A≥4.

**PROVED ON PAPER.** The height parameter and the geometric trim can be chosen independently. Use the polygon Tδ from Definition 4.1. Set s(x)=x₁+x₂ and write Df=f(x)+f(z)−2f(y). Corollaries 4.5 and 4.7 give two cases for each modular midpoint row. In the first, D(s²)≥δ²/2. Since g ranges between zero and 1/4, the folded term 6Dg can lose at most 3, and the squared endpoint cost is at most 2. Thus Aδ²/2≥5 suffices. In the other case D(s²)=(d₁+d₂)²/2 and Dg≥d₁²/2. Twice the residual is at least the nonnegative quadratic expression for the half-square. These deductions apply also to rows with coincident endpoints. Choosing δ=2ε/3 gives Aδ²/2=16/3. [EHPS, Definition 4.1 and Corollaries 4.5 and 4.7](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER + COMPUTED.** For 0≤δ≤1/6 the polygon area is 7/24−7δ/12+3δ²/4. At ε=1/12, trimming at δ=1/18 increases the area by 23/1728 with the same height. At ε=1/6 the open half-square increases the area by 5/144 relative to the original polygon. These are lower bounds for the fixed-height optimization. Its exact maximum is still undetermined. Neither benchmark exceeds 7/24. The heights are bounded at fixed parameters, giving the usual cap exponent 1 in the order of a planar block with two comparable coprime coordinate denominators. [Area derivation and cap convention](Fixed-height-three-dimensional-test.md)

**COMPUTED.** A second proof for the open T₁/₁₈ at A=3456 covers all 162 combinations of endpoint polygons, middle polygon and integer carry. With unordered endpoint polygons, exactly 145 branches have empty interior in the strict polygon inequalities, five occupied branches have zero minimum residual on their closures, and twelve have positive minimum. Replay `python work/phase8_calibration_correction.py` from the research directory using standard Python 3. This checks the rational continuum certificate and both areas without a solver. With `z3-solver` installed, `--generate` reconstructs the certificate. [Replay](../work/phase8_calibration_correction.py) · [Exact certificate](../work/phase8_qp_fixed12_trim18.json) · [Verifier and convexity argument](Continuum-quadratic-certificate.md)
