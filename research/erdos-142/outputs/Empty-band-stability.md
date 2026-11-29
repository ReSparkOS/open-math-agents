# How much missing area can enter the empty diagonal band?

**PROVED ON PAPER with COMPUTED certificates.** Let T be the limiting EHPS planar footprint and let D be the band where 5/12 < (x+y mod 1) < 2/3. Let S be any measurable admissible set with any real height, and write δ = area(T ∖ S). For 0 < a < 1/60 and any multiple Q of 100 with Q ≥ 200 and 2/Q < a,

    area(S ∩ D) ≤ a²/2 + (902 + Q − 1)δ.

In particular a footprint retaining T almost everywhere has zero area in D. As δ tends to zero the bound is O(δ^(2/3)). This is a stability estimate for one band. It does not bound gains in the rest of the torus, and it does not prove that deletions of area δ can buy at most δ in this band.

**PROVED ON PAPER.** The order-60 certificate and the two saturated axis strips from the earlier reduction bound the contribution outside the triangle R by (2 + 60²/4)δ = 902δ. Here R consists of the points p = (1/2−u,1/6−v), u,v>0, s=u+v<1/60. On each of the two axis strips the missing area pays for all additions by the circle bound. On the residual rejected order-60 chambers, a subgroup translate with an addition must contain a missing T point. There are exactly 60²/4 sites of the band on almost every such translate. Integrating the count proves the coefficient 60²/4. [Order-60 reduction and proof](Empty-diagonal-band.md)

**PROVED ON PAPER.** The part of R with s ≤ a has area a²/2. On the rest of R use the oblique circle p+t(2,−3) with t in the *same* cyclic group of order Q for every p. The interval (1/4−s,1/4−s/2) has width s/2 > 1/Q, so one of its grid points can serve as the auxiliary middle in the oblique midpoint obstruction. All the other sites required by the obstruction belong to T. If p belongs to S, some point p + k(2,−3)/Q with 1 ≤ k < Q must therefore belong to T ∖ S. Each of these Q−1 translations preserves area, regardless of which obstruction is used at p. Integrating the sum of their indicators adds at most (Q−1)δ. The independent exact checker verifies the requisite interval inclusions on the full range of parameters. [Oblique obstruction referee](../work/phase6_empty_direction_referee.py)

**PROVED ON PAPER.** For δ=0, send a to zero. For positive δ sufficiently small, choose a=(2δ)^(1/3) and Q=100(⌊2/(100a)⌋+1). Since a<1/60, this gives Q ≥ 200 and 2/a < Q ≤ 2/a+100. The bound is then at most (3/2)(2δ)^(2/3)+1001δ. The estimate applies to arbitrary heights. The proof combines a finite enumeration with exact real inequalities. [Full zero-deletion theorem and proof](Empty-band-completion.md)
