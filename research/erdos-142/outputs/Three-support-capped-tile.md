# The three-support wall and the capped denominator

**COMPUTED.** At trim and score slack \(\epsilon=10^{-9}\), the combined tile has physical area and coefficient in the rational intervals
\[
0.296274826006\le\theta\le0.296274826058,\qquad
2.649522256254\le2\sqrt{\log_2(1/\theta)}\le2.649522256447.
\]
On the identical three-support wall, capping adds at least \(0.000000493415\) area. The unclipped area is between \(0.296274332540\) and \(0.296274332591\). These comparisons concern actual positive-trim sets.

### Construction and verification

Keep the rational parameters \(d=13/42,\ L=8/13,\ \xi=1/98,\ x=1/384\) and all cut, roof and score conventions of the [capped-pole construction](Capped-pole-tile.md), with the following modification. For \(r\in\{1/48,3/32,1/6\}\), form the tangent coefficients \((\lambda_r,\mu_r)\) by that construction's formula. The old displacement at level \(s\) and the lower horizontal boundary for levels \(z>h\) are
\[
\tau(s)=\xi\min_r\{\lambda_r+2\mu_r(c-s)\},\qquad
E(z)=\min_r\{\beta_r+g_r(z-h)\},
\]
where \(\beta_r=T+\xi(\lambda_r+\mu_r D)\) and \(g_r=1-2\xi\mu_r\). Thus the new upper boundary is \(R(a)=\min(H,L-a,\max(h,\max_r(h+(a-\beta_r)/g_r)))\). In the tall branch of the lower-corner guard use the displayed \(E(z)\). Keep \(\phi_0(a)=L-\xi-\max(a,x)\), \(\phi(a)=\phi_0(a)+\epsilon\) and the same positive zero-score threshold.

**COMPUTED.** The [joint verifier](../work/phase23_piecewise_capped.py) rechecks 211 possible geometric failures on the actual piecewise wall. It adds five exact real-arithmetic tests for upper and lower mixed returns, the positive score margin, zero returns, and separation of the zero sheet from the low corner. All 216 counterexample systems are unsatisfiable. The verifier integrates the actual piecewise threshold, subdividing at every change of affine boundary and at \(a=x,2x\). It bounds quadratic roots with integer square roots and logarithms by positive rational series with explicit tails.

**PROVED ON PAPER.** The new height is \(J(a,n)=\phi(a)(n/\phi(a))^k\) with \(k=20\,000\,000\,000\). The checked score margin gives a rank gain bigger than \(5/2\) and the bounded-height assembly then applies. The grid cap exponent is 2. **LEAN-CHECKED.** The generic [clipped-rank module](CappedPerspectiveRank.lean) establishes convexity, the denominator formula and preservation of the upper-row comparison. The complete three-support tile calculation here is an exact computational certificate.

**PROVED ON PAPER.** For these parameters the area gained by clipping does not depend on which of the three upper supports is active. On \(0<a<2x\), both comparison roofs at \(a\) and \(a/2\) equal \(h\); outside that interval the zero threshold is unchanged. For the odd sheets, only the guard with \(z=D+2n<h\) can change: at \(z>h\) the least endpoint abscissa \(E(z)\) is greater than \(x\), and at any prospective failure the middle abscissa is also greater than \(x\). On the changed range the roof imposes no horizontal restriction and \(L-n>1/2\). Thus both contributions to the difference occur on wall-independent domains. The argument also applies to any further supports preserving these inequalities.
