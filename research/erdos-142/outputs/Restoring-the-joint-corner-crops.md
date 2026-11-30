# Restoring either old cut requires paying its area elsewhere

**LEAN-CHECKED.** In the joint corner tile with \(L=153/265\), the entire open vertical crop of the old 00 sheet and the entire open diagonal notch of the old 01 sheet are individually forced by strict separation of the old and new height levels. For each discarded point \(p\), the certificate produces a retained old point \(q\) and a retained new midpoint \(m\) with \(p+q=2m\) and \(p_x<q_x\). Both partners belong to the explicit finite area witness. The two theorems are named vertical_zero_cover and odd_notch_cover. Any height which keeps both endpoints strictly below the new middle violates even weak midpoint convexity on this row. [Lean certificate](JointCornerRestoration.lean)

**PROVED ON PAPER.** The partners can also be chosen so that any attempt to restore the two crops while deleting portions of the old tile loses at least the total restored area. This assumes the upper patch is retained and that restored points still receive old-tier heights. The statement counts area on the physical torus.

Set \(X=L/2\), \(A=X+1/2\), \(D=9/848\), \(\eta=10^{-8}\), and let \(R\) be the upper cap. For \(R/2<s<D\), \(\eta<v\), \(s+v<R\), set \(w=(A+s,1-s+v)\). The physical midpoint \(w/2\) belongs to the right-hand 00 trapezoid of the new patch. The retained old trapezoid used throughout has inequalities
\[
  1/2<q_x<193/351,\qquad 2q_x+q_y>104848/93015,\qquad q_x+q_y<571/530.
\]
Write \(q=w-p\). The coordinate sums of \(q\) and the supporting linear form satisfy
\[
  q_x+q_y=1+A+v-(p_x+p_y),\qquad
  2q_x+q_y=1+2A+s+v-(2p_x+p_y).
\]
The exact value of \(R\) and the tile's coordinates are recorded in the [construction](JointCornerFrame.lean).

1. On the removed 00 sheet, \(1/4<p_x<X+D,\ p_y<1/2,\ p_x+p_y>18/25\). The last bound is the previously checked zero_level_min. Fix \(v=2\eta\). Any choice \(\max(R/2,p_x-X)<s<D\) puts \(q\) in the retained old trapezoid. Its only binding wall as \(p_x\) increases is \(q_x>1/2\).
2. On the removed 01 sheet, \(p_x>1/4,\ p_x+p_y>321/265+1/(2\cdot10^{12})\), and \(t=2p_x+p_y<t_* =11328900000003869/7738000000000000\). Keep \(s=(R/2+D)/2\) fixed. As \(s+v\) increases to \(R\), the old side condition \(2q_x+q_y>104848/93015\) eventually holds, since \(104848/93015+t_*=1+2A+R\). All other walls hold for \(v\) sufficiently close to \(R-s\).

For measurable restorations \(E_0,E_1\) in these respective open cuts, take a sequence of common bases for each part. In the first part let \(s_j\uparrow D\) and set \(v=2\eta\). In the second let \(s+v_j\uparrow R\) at the indicated fixed \(s\). On each part, the subset where the common partner is valid exhausts the set in measure. Indeed the indicator of partner validity tends pointwise to one and is bounded by one. For a fixed base \(w_j\) the reflection \(p\mapsto w_j-p\) preserves area. Each valid image must have been deleted from the old trapezoid. The two images lie in disjoint intervals for the coordinate \(q_y\). The first has \(q_y>1-D-1/2>0.48\). In the second, \(p_x<t_*-(321/265+1/(2\cdot10^{12}))<0.253\), so \(p_y>0.95\) and \(q_y<0.05\). Add the two image areas and pass to the limit. This proves that the old deletion has area at least \(|E_0|+|E_1|\), even when both cuts are redesigned together.

The argument leaves open modifications that remove part of the upper patch or change the height ordering.
