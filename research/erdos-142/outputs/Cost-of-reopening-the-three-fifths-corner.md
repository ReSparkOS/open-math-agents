# What it costs to reopen the cut at \(a=1/2\)

**PROVED ON PAPER.** In the three-fifths construction keep the old polygons and the root score \(F(a,n)=n/(C-a)\), with \(L=3/5\), \(C=L+u<1\), and \(0<\varepsilon<1/48\). In the new strip the tag \(10\) is initially present on the entire region \(0<a<1/2,\ b=L-a-n>0,\ \eta<n<3/10\). Let \(S\) be any measurable set of distinct bases at which one or more new lifts are added beyond this cut, so \(a>1/2\), \(b>0\), \(n>\eta\). If the mixed-return rule still requires the endpoint to have larger root than the middle, then **at least \(|S|\) of physical area must be removed from the original tag \(10\)**. Here \(|S|\) is area in the \((a,n)\) chart. Three added tags supply at most \(3|S|/4\) in physical area. The result also holds for the power rank \(J=(C-a)F^k\) for integer \(k\ge1\) if mixed returns require \(J_e\ge\kappa J_m\) for some fixed \(\kappa>2\).

For a small positive parameter \(t\), take the single old point
\[
  p_t=(1/2-t/2,\ 1-L/2).
\]
It lies inside the upper-left old polygon: its level is \(c-t/2\) with \(c=6/5\), and the limits of its level and its slanted coordinate \(p_{t,1}+p_{t,1}+p_{t,2}\) are \(6/5\) and \(17/10\). For any new middle \(m=(a,n)\in S\) set
\[
 a_e=2a-1-t,\qquad n_e=2n+t,\qquad b_e=1-L+2b .
\]
For all sufficiently small \(t>0\) depending on \(m\), these are original tag-\(10\) base coordinates: \(0<a_e<1/5\), \(\eta<n_e<3/10\), and \(b_e>0\). With \(m\) on any of its tags \((i,j)\), the point \(p_t\) and this physical endpoint yield a modular midpoint row. In fact the two coordinates of \(p_t+\operatorname{lift}(e,1,0)-2\operatorname{lift}(m,i,j)\) are \(1-i,-j\).

At \(t=0\) the endpoint-to-middle root ratio is
\[
 \frac{2(C-a)}{C-2a+1}<1
\]
because \(C<1\) and \(1/2<a<L<C\). The strict inequality persists for small positive \(t\). For the power-rank formulation the ratio at zero is twice this quantity raised to \(k-1\), hence at most two. Continuity gives the same exclusion at every sufficiently small positive \(t\) under the stated gain condition. [Lean-checked coordinate identities and strict root comparison](ReflectedCornerCharge.lean)

For each fixed \(t\), let \(S_t\) be the subset of \(S\) on which the endpoint is eligible and the return violates the required gain. Every point of its image on tag \(10\) must be absent. The map from \((a,n)\) to \((a_e,n_e)\) is a dilation by two followed by translation, hence multiplies area by four. Passing to the physical tag divides area by four. The physical area missing is therefore at least \(|S_t|\). For \(t\downarrow0\) every point of \(S\) is eventually in \(S_t\); dominated convergence proves the claim. Changes to the old partner set or to the height can invalidate this lower bound. [Three-fifths tile and height](Thirds-cut-rational-witness.md)

