# Charging a fourth lift to the flat tile

**PROVED ON PAPER and COMPUTED.** Keep the flat-wall data \(L=7/12\), \(H=3/8\), \(\epsilon=10^{-9}\), \(C=L-\epsilon\). Allow arbitrary removals of original old and new points and arbitrary additions of the \(11\) tag on the original open strip. Surviving original points retain the flat tile's assigned heights. New points may have arbitrary heights satisfying the physical midpoint inequality. If any one of the probes specified below survives, the net area gain is at most \(\epsilon/4=2.5\cdot10^{-10}\). In particular this covers arbitrary combined lower-old and low tag-\(01\) cuts. [Original geometry and height](FlatCornerTile.lean) · [Four exact counterexample checks](../work/phase29_restructure_fourth.py) · [Transcript](../work/phase29_restructure_fourth.log)

Write \(a,r\) for the two coordinate deficits of an added fourth lift, so \(n=L-a-r\) and the physical site is \(e=(1-a/2,1-r/2)\). A suitable probe is any original odd tag at doubled base \((1-b,1-z)\) with \(1/3\le b\le17/48,\ \epsilon/2\le z\le\epsilon\). Its level \(m=L-b-z\) belongs to the original strip. Fix one surviving probe.

Take an addition with \(r>2\epsilon\). Reflection in the probe gives the physical site
\[
 p=(1-b+a/2,r/2-z).
\]
It is in the original lower old polygon. Both coordinates lie in \((0,1)\); its first coordinate exceeds \(1/2\), its sum lies in \((L,L+1/2)\), and \(p_1-1/2+p_1+p_2-L>3/67\). Its sum with \(e\) is congruent to the doubled probe. The exact checks verify these inequalities over the complete real input range.

If the original tag \(10\) at the same base as \(e\) was deleted, charge it to the addition. Otherwise repeated-endpoint rows with the same doubled base force the height of \(e\) to equal its retained cousin's height. In that case \(p\) must be removed. Indeed the probe root satisfies \(m/(C-b)\ge1\), whereas
\[
 (1+\epsilon)n/(C-a)\le1 \quad\text{whenever } r>2\epsilon.
\]
The fixed exponent obeys \((C-1/2)(1+\epsilon)^k/C\ge5/2\). Therefore the probe's rank \((C-b)(m/(C-b))^k\) exceeds the corresponding endpoint rank by a factor of at least \(5/2\). The positive rank scale and its uniform floor swamp the possible energy difference of one. The probe sits above both the new endpoint and every original old point, contradicting the strict mixed chord inequality if \(p\) remains.

Both charge maps preserve physical area. The first is a half-period translation to an original odd sheet. The second is reflection to the lower old polygon. Each is injective and their images are disjoint. The remaining additions have \(0<r\le2\epsilon,\ 0<a<1/2\), hence physical area at most \((1/4)(2\epsilon)(1/2)=\epsilon/4\). The condition that some probe survives matters. Deleting that entire high strip, or reassigning the heights of retained points, requires another argument.
