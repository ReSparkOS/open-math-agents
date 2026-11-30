# A level-only height restores odd sites without shrinking the zero sheet

**COMPUTED.** At trim and score slack \(10^{-9}\), the tile has area \(0.296280202018\le\theta\le0.296280202070\), giving
\[
2.649502495655\le 2\sqrt{\log_2(1/\theta)}\le 2.649502495847 .
\]
Compared with the same wall and the same abscissa cap, the added perspective increases physical area by between \(0.000001751514\) and \(0.000001751515\). All of these added points are on the two odd sheets. The new denominator involves the level, so this change concerns the height as well as the region.

### The construction

Start from the [fourteen-support sharp-wall tile](Sharp-signed-wall-and-capped-tile.md), set \(x=1/560\), and keep its old polygons, outer roof and zero-site rule. Let \(\epsilon=10^{-9},\ b_*=10^{-6}\), and use the previous \(C_0=L-\xi,\ C=C_0+\epsilon\). Define
\[
  p(a)=C-\max(a,x),\qquad
  \gamma=(C-x)/h,\qquad B(n)=b_*+\gamma n.
\]
In addition to the previous odd-site acceptance rule, admit a site \((a,n)\) when
\[
  n<(h-D)/2-10^{-5},\qquad
  (1+\epsilon)nB(D+2n)<(D+2n)(C_0-\max(a,x)).
\]
On the enlarged new domain take the maximum of the former rank and \(B(n)(n/B(n))^k\), using \(k=40\,000\,000\,000\) in every term. Use the same squared-energy correction and bounded old-height assembly.

### Why a new return is affordable

**PROVED ON PAPER.** On any odd return the endpoint level exceeds twice the middle level. The function \(F(n)=n/B(n)\) is increasing, and
\[
  F(n_e)\ge(1+\epsilon)F(n_m)
\]
because \(\epsilon B(n_e)\le b_*\) throughout the box. On an upper return the old abscissa-dependent score still propagates. On a lower return to a newly accepted middle we have \(n_e>D+2n_m\); its acceptance rule and monotonicity imply
\[
 F(n_e) \ge (1+\epsilon)n_m/p(a_m).
\]
Thus the maximum of the two scores propagates on every odd return. For a zero endpoint the previous abscissa-dependent comparison still applies. In addition its previous acceptance threshold is at least \((1+\epsilon)h/(C-x)\), since \(R(a_e/2)\ge h\). This exceeds \((1+\epsilon)F(n_m)\) for every possible middle because \(F(n)<1/\gamma=h/(C-x)\). The zero rule therefore needs no extra exclusion. No new zero point can occur on the added lower levels, by the checked zero-level lower bound.

The three perspective denominators lie between \(10^{-6}\) and 1 on the tile: the older two are \(C-a,C-x\), the new one is \(B(n)\). Consequently a \(1+\epsilon\) gain in the largest score gives more than a \(5/2\) gain in the largest rank: Bernoulli gives \((1+\epsilon)^{10^9}\ge2\) and \(10^{-6}2^{40}>5/2\). Boundedness and the positive minimum rank follow from the fixed trims. The new denominator is affine in \(n\); its perspective and the maximum of the three perspectives are midpoint convex. The square-distance term and the integer transfer have the same mesh cap exponent 2.

**LEAN-CHECKED.** [LevelFloorRank.lean](LevelFloorRank.lean) proves midpoint convexity of the combined rank and the level-doubling inequality at arbitrary nonnegative levels. Both compile with the standard axioms.

**COMPUTED.** The [joint reproduction script](../work/phase23_level_floor.py) replays 211 physical/baseline and five clipped-score systems, and three additional inequalities for the level-only score. All 219 possible-counterexample systems are unsatisfiable. The reported area uses the two exact one-variable corner integrals. Below the new cutoff the new guard dominates the old one; outside it the original area applies. The old separator is \(2\epsilon\) throughout. This calculation and its numerical coefficient are separate from the generic kernel-checked height lemma.
