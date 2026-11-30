# Optimizing all shoulder displacements on the flat-wall family

**PROVED ON PAPER and COMPUTED.** A uniform horizontal displacement, clipped at the physical boundary, maximizes the limiting area formula over all measurable level-dependent displacements of the shoulder. This holds with the two original upper old polygons fixed, the lower old polygon free to delete arbitrary sites, both odd tags occupying the enlarged strip, and the zero tag subject to the construction's usual score cutoff. For every outer parameter \(1/2<L<2/3\) with \(A=L\), the area is **below \(0.297136\)**. Some outer parameters have further restrictions from the mixed rows, which can only lower the upper bound. [Global rational certificate](../work/phase29_restructure_full_ridge.py) · [Transcript](../work/phase29_restructure_full_ridge.log)

**COMPUTED.** At \(L=18/31\) the rational displacement \(23/500\) and trim \(10^{-9}\) yield physical area in \([0.297134903293,0.297134903341]\). All 212 exact counterexample tests pass. The existing integer transfer gives an eventual exponent coefficient at most **2.646363551691**. This improves the nearby \(2/43\) displacement by more than \(1.44\cdot10^{-7}\) in area. The gain falls short of \(10^{-4}\). [Rational area and fixed witness](../work/phase29_restructure_shoulder.py) · [Transcript](../work/phase29_restructure_shoulder.log) · [Earlier construction and its scope](Constant-wall-guard-free-corner.md)

## The deformation and its exact old cost

Write \(T=L-1/2,\ h=3T,\ V=1-3L/2,\ H=h+V,\ U=L-H=T+V\). The upper old pieces start at level \(B=L+1/2\) and end at \(c=(3-L)/2=B+V\). At trim zero the basic strip \(0<a<1/2,\ 0<n<R_0(a)\) has roof
\[
 R_0(a)=\min(L-a,H,\max(h,h+a-T)).
\]
At each level \(n=h+s\), \(0<s<V\), allow the entire horizontal section to extend from the usual \(a=T+s\) down to \(a=l(s)\), where \(0\le l(s)\le T+s\). Define \(d(s)=T+s-l(s)\). We keep the condition \(a+n<L\). The same physical roof applies to both odd tags. The zero tag may occupy any portion above \(R(a/2)(L-a)/(L-a/2)\), with \(R\) the upper envelope. Allowing a smaller zero sheet cannot raise the maximum. These conditions leave other layer orders and other score cutoffs open.

At old lower level \(L+t\) write \(x=p_1-1/2\), so \(0<x<\min(1/2,T+t)\). With the upper-left polygon kept, a new section at height \(h+s\) forces the deletion of this lower point if \(s>t\) and \(x+t<d(s)\). The upper-left partner then has sum \(B+s-t\), and its freely varying first coordinate allows every new abscissa between \(-x\) and \(T+s-t-x\). This is also sufficient for the old–old exclusion. Two right old endpoints have unwrapped first-coordinate sum above one, two upper endpoints have total level above two, and any coordinate wrap sends the total below the new strip. The only remaining pair is the one just described. [Physical old-pair price](Active-shoulder-price-of-a-lower-corner.md)

Filling holes vertically below the top occupied level does not increase that deletion cost. If the roof at \(a\) was provided at \(s'>s\), placing the same \(a\) at \(s\) needs only a displacement at most \(d(s')-(s'-s)\). Every newly forced old deletion was therefore already forced at \(s'\), in the limit for open endpoints. For an upper bound one may fill down to the baseline roof. Taking essential envelopes suffices for area upper bounds, since any exceptional old constraints can only increase the necessary deletion. The resulting roof is nondecreasing until it meets the physical ceiling and equals \(L-a\) on \([U,1/2]\). Consequently \(R(a)/(L-a)\) is nondecreasing, and the zero threshold lies below \(R(a)\).

Take horizontal displacement depths \(y>0\), let \(E_y=\{s:d(s)>y\}\) and \(r_y=\operatorname{ess\,sup}E_y\), with value zero for an empty level. Transform from \((x,t)\) to \((y,t)=(x+t,t)\). For \(y\le U\), the old width condition is exactly \(t>(y-T)_+/2\), as \(t<V\) and \(T+V=U\le1/4\). The old area charged per unit \(y\) is at least
\[
 \left[\min(y,r_y)-(y-T)_+/2\right]_+.
\]
For a uniform clipped cut this is exact. This correction matters when the proposed displacement exceeds the bottom old width \(T\).

## Maximizing one depth at a time

The three new sheets have total limiting physical area \(\int_0^{1/2}\omega_L(a)R(a)\,da\), where
\[
 \omega_L(a)=\frac34-\frac12\,\frac{L-2a}{L-a}\,\mathbf1_{a<1/4}.
\]
This follows by substituting \(a\mapsto2a\) in the integral of the zero cutoff and using the physical Jacobian \(1/4\). In particular \(0<\omega_L\le3/4\). The marginal gross gain at displacement depth \(y\) is at most \(\int_{E_y}\omega_L(T+s-y)\,ds\). Nonzero depths require \(s>(y-T)_+\).

If \(r_y<y\), gross gain is at most \(3[r_y-(y-T)_+]_+/4\), at most the old charge. If \(r_y\ge y\), the old charge is already \(y-(y-T)_+/2\), independently of how many heights participate. Filling all physically available \(s\) then gives the greatest gain
\[
 F_L(y)=\int_{(T-y)_+}^{(U-y)_+}\omega_L(a)\,da .
\]
The weight is nondecreasing, so \(F_L\) is nonincreasing. The old price \(y-(y-T)_+/2\) strictly increases. Taking precisely the depths before their crossing is thus optimal, and all these layers are compatible. They give \(d(s)=\min(y_*,T+s)\) for a single \(y_*\). The crossing occurs before \(V\) because \(F_L(V)\le3[V-(V-T)_+]_+/4\). This establishes the maximizing shape without assuming any regularity of the original displacement. For positive displacements with \(y_*\le T\), the crossing solves
\[
 y_*+V/4=(L/2)\log\!\left(\frac{1/2+y_*}{1/2-V+y_*}\right).
\]

**LEAN-CHECKED.** Given the two geometric estimates for a layer's gross gain, the kernel verifies that taking a partial height range cannot beat the better of taking the entire level and taking none. It also verifies the single-crossing cutoff implication. The geometric cost, area integrals and numerical enclosures above have their separate paper proofs and executable certificates. [Layer inequalities](ShoulderLayerCost.lean) · [Lean 4.33.1 transcript](../work/phase29_restructure_layer_lean.log)

## Certified limiting and positive-trim comparisons

| \(L\) | Optimal displacement, bounded to \(10^{-12}\) | Limiting supremum, bounded to \(10^{-12}\) |
|---|---:|---:|
| \(7/12\) | \([0.044774212383,0.044774212384]\) | \([0.297131807299,0.297131807300]\) |
| \(18/31\) | \([0.046013601650,0.046013601651]\) | \([0.297134904365,0.297134904366]\) |

These limiting suprema are approachable by genuine positive-trim admissible tiles. For each outer parameter the row verifier accepts an interval containing \(y_*\) simultaneously for every \(0<\epsilon\le10^{-9}\). The fixed-height construction gives cap \(O(m^2)\) on a side-\(m\) grid for each fixed trim, and the physical areas converge by bounded convergence. [Parameterized 212-query verifier](../work/phase29_restructure_uniform_rows.py) · [Transcript](../work/phase29_restructure_uniform_rows.log)

At finite trim the upper-left partner needs \(s>t+\epsilon\), shortening each old price slice by at most \(\epsilon\). Its expanded upper-left wall, of size \(2\epsilon\), only strengthens that charge. The old upper polygons have total width at most their zero-trim width. Lowering the zero denominator from \(L\) to \(C=L-\epsilon\) increases the allowed zero area by at most
\[
 \frac{H\epsilon}{8}\frac{1/4}{(L-1/4-\epsilon)(L-1/4)}.
\]
Indeed the derivative of \((L-a)/(L-a/2)\) in \(L\) equals \((a/2)/(L-a/2)^2\); the extra multiplicative safety factor \(1+\epsilon\) shrinks the zero sheet. Combining this with \(\epsilon U\) for old deletions gives less than \(2\epsilon\) at both listed points.

For the global certificate, the uniform-at-depth shape has roof \(R_{L,y}=\min(L-a,H,\max(h,h+a-T+y))\) and old price \(P(y,T)=y^2/2-(y-T)_+^2/4\) for \(y\le V\). On \(l\le L\le r\), the roof increases with \(L\), the weight decreases, the original old mass \(O(L)=(1/4-T^2)/2+(1-L)/4\) decreases, and the price increases. A valid upper function is
\[
 \Psi(y)=O(l)-P(y,l-1/2)+\int_0^{1/2}\omega_l(a)R_{r,y}(a)\,da .
\]
Its integral term has nonincreasing derivative, and the price has curvature at least \(1/2\). Therefore \(\sup\Psi\le\Psi(y_0)+|\Psi'(y_0)|^2\) at any trial displacement. The program evaluates both terms using rational bounds on logarithms, subdivides the full \(L\)-interval, and accepts only when this inequality proves the target. Floating-point arithmetic chooses trial points only. All 2,369 accepted intervals pass the exact bound. [Full-parameter verification](../work/phase29_restructure_full_ridge.py) · [Transcript](../work/phase29_restructure_full_ridge.log)
