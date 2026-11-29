# The exact trim at one fixed EHPS height

**PROVED ON PAPER + COMPUTED.** Fix h(x)=3456(x₁+x₂)²+6(x₁ mod 1/2)² on ordinary unit-square representatives. Write Tδ° for the union of the three **open** polygon interiors in EHPS Definition 4.1 with geometric trim δ. For δ≥0 this footprint obeys the squared-distance height inequality on every modular midpoint row if and only if

    δ ≥ δ* = (√19031 − 1)/3460.

The largest certified area in this nested family at this height is exactly 7/24−7δ*/12+3δ*²/4, approximately 0.26975234. The chosen height corresponds to ε=1/12, while δ* is approximately 0.03958176. The result optimizes one polygon family and one height. The unrestricted planar area and the asymptotic integer problem remain open. [Published polygons and height](https://arxiv.org/html/2406.12290v1#S4) · [A general finite-height calibration](Fixed-height-calibration-correction.md)

## Two configurations set the threshold

**PROVED ON PAPER.** Label the published low polygon 0, the upper polygon with x₁>1/2 by 1, and the upper polygon with x₁<1/2 by 2. A branch specifies the polygons of x,y,z and the integer carry x+z−2y. Use the gap R=h(x)+h(z)−2h(y)−‖x−z‖². Across each branch it is a convex quadratic in the endpoints, because the common quadratic matrix Q satisfies Q−2I positive semidefinite. [Convexity and finite dual verification](Continuum-quadratic-certificate.md)

**COMPUTED.** At δ=1/26, the verifier certifies 143 empty branches, five occupied branches with minimum zero on their closures, and twelve with strictly positive minimum. This covers 160 of the 162 branches. These bounds remain true as δ increases because the polygons are nested and the height stays fixed. The remaining two branches have polygon and carry data ((1,1,2),(−1,1)) and ((1,2,2),(0,0)). [Rational certificate](../work/phase8_exact_trim.json)

**PROVED ON PAPER + COMPUTED.** For each of those two branches, throughout 1/26≤t≤1/25 the same endpoint coordinates minimize R on the closure at trim t. In coordinate order (x₁,x₂,z₁,z₂), they are

    p(t) = (3/4−t/2, 1/2, 1/4+t/2, 1).

Four binding constraints, written with nonnegative slack on the feasible side, are −x₂≥−1/2, −x₁−z₁≥−1, 2z₁+z₂≥3/2+t and −z₂≥−1. In that order the multipliers are

    3456t−1,     3460t+4,     3460t+1,     2+4t.

They are all positive and the combined normal is the gradient at p(t). Convexity therefore certifies the minimum. Its value is

    R(p(t)) = 1730t²+t−11/4.

**PROVED ON PAPER + COMPUTED.** The verifier checks every feasibility slack and gradient identity at both ends of the rational parameter interval. All constraint normals are constant, all right sides and multipliers are affine, and the gradient of the fixed quadratic at an affine point is affine. These checks imply all the same statements throughout the interval. The residual identity has degree at most two and is checked at three distinct rational trims. For each of the two branches a separate rational point satisfies all inequalities strictly at 1/25, hence also at every smaller trim in the interval. When the minimum is negative, points along the segment from p(t) toward this strict point yield a negative residual **inside** the polygons. This avoids relying on a row consisting only of boundary points.

**PROVED ON PAPER.** The increasing quadratic has a unique positive root δ* between 1/26 and 1/25. All 162 branches pass at that root. For trims in [1/26,δ*) the two branches provide failures, and nesting propagates the failures to every smaller trim and admissibility to every larger trim. The area formula for 0≤δ≤1/6 gives the stated maximum. For fixed h the usual planar block cap exponent is 1 for two comparable coprime coordinate denominators. [Area calculation](Fixed-height-three-dimensional-test.md) · [Cap convention](EHPS-follow-up-and-lift.md)

**COMPUTED.** The rational trim 1/25 at this height already gives area 4043/15000. At the other proposed calibration, A=864 (ε=1/6), a separate certificate verifies the trim 1/13, with area 1019/4056, strictly above 1/4. The latter is a lower benchmark; this calculation does not determine its critical trim. Run `python work/phase8_exact_trim.py` from the research directory to replay both cases without a solver. With `z3-solver` installed the `--generate` flag reproduces the certificates. [Checker](../work/phase8_exact_trim.py) · [Certificate](../work/phase8_exact_trim.json)
