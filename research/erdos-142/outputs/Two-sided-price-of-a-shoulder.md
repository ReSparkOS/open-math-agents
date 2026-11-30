# The exact price of keeping the uniformly shifted shoulder

**PROVED ON PAPER.** Allow arbitrary measurable deletions from *both* old endpoint regions. Keep the three-support walls and the occupied high shoulder obtained by subtracting a displacement $\delta$ from every intercept. Require that a pair of surviving old points never has an occupied new midpoint. For $\delta=(\min_i g_i)v$, at either $v=1/64$ or $v=33/1024$ and with trim $\varepsilon=0$ or $10^{-9}$, the infimum of the total old area that must be deleted is exactly the [one-sided price](Active-shoulder-price-of-a-lower-corner.md). The same proof applies whenever the endpoint and shoulder sections satisfy the stated open-interval conditions. The result concerns deletions from this fixed tile and the stated midpoint-exclusion requirement.

Write $\ell(n)=\min_i(\beta_i+g_i(n-h))$. With $x=p_1-1/2$ and $t=p_1+p_2-A$ on the lower old polygon, its width is $x_{\max}(t)=\min(1/2,A+t-1/2)$. The sharp price is
$$
P_\varepsilon(\delta)=\int_0^{H-h-\varepsilon}
\min\{x_{\max}(t),[\,\delta-\varepsilon+\ell(H-t)-\ell(H)\,]_+\}\,dt .
$$
The map $(t,x)\mapsto p$ has Jacobian of absolute value one. The old cut that deletes this portion of the lower polygon attains the price by the one-sided calculation.

For the reverse bound, fix a sufficiently small $\eta>0$. Put $n=H-\eta$, $a=\ell(n)-\delta+\eta$, and $w=(1-a,1-L+n+a)$. Here $n>h+\varepsilon$ and $\ell(n)-\delta<a<\min(1/2,L-n)$. Thus an odd lift of $w$ is an actual occupied new midpoint. Take all lower endpoints $p$ with
$$
0<t<n-h-\varepsilon,\qquad 0<x<x_{\max}(t),\qquad x<\ell(n-t)-\varepsilon-a .
$$
For each such $p$ the reflected point $z=w-p$ belongs to the upper-left old polygon. Its level is $B+n-h-t$, between $B+\varepsilon$ and $c$. Its first coordinate is $1/2-x-a$. The upper wall requires $x<\ell(n-t)-\varepsilon-a$, precisely the last displayed inequality. The other upper-section limits hold throughout this level interval. This gives a family of forbidden pairs whose lower and upper ends are disjoint, paired one to one by an area-preserving reflection.

Any allowed deletion must hit one end of each pair. The area deleted is at least the area of this lower family, even if the choice of which end to delete varies arbitrarily. As $\eta$ decreases to zero the family increases to the domain in the price integral, up to boundary. Indeed, for fixed $t\ge0$, the difference $\ell(n-t)-\ell(n)$ increases weakly with $n$ by concavity. Continuity of measure from below proves the bound. Only one midpoint is used in each lower estimate, so no costs from different midpoints are added.

**LEAN-CHECKED.** The matching inequality for arbitrary measurable deletion sets, its physical specialization to $p\mapsto w-p$, and exact attainment for one fixed midpoint use only the standard axioms. The explicit identification and limiting argument above are proved on paper. [Matching theorem](ShoulderPairCover.lean) · [Lean transcript](../work/phase26_shoulder_pair_cover_lean.log)

**COMPUTED.** A rational polygon checker constructs each matched pair of endpoint polygons and verifies equal areas, all endpoint inequalities, and agreement of its limiting area with a separate integral. It runs at both widths and both trims. At $v=1/64$ and zero trim the required loss is exactly $47963977/409360474112$. At $v=33/1024$, two wall segments contribute. At both widths the occupied center with $\eta=2^{-32}$ already certifies the price to within $10^{-10}$ of area. [Checker](../work/phase27_reflected_corner_price.py) · [Exact output](../work/phase27_reflected_corner_price.log)

