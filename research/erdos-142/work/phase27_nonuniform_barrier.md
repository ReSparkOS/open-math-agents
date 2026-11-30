# Moving the three shoulder intercepts independently

**PROVED ON PAPER, with exact rational integration below.** In the fixed three-support construction, independent real shifts of all three intercepts give limiting physical area at most **0.296939955107**. This rules out an increase of 0.0001 from 0.296865935. The price allows any measurable deletion from the lower old polygon that excludes every old–old row through a new midpoint. The two upper old polygons and both full high odd sections are retained. The zero sheet uses the original uniform pole, and the low guard is calibrated to the moved shoulder. Trims tend to zero with the intercepts fixed. Changes to the old upper partners, the score or the pattern of occupied high sections would require a different calculation.

Write ℓ for the original increasing, concave, three-line minimum, and l for the minimum after arbitrary signed intercept shifts. Both are functions of level n on [h,H]. Write g₋ and g₊ for the least and greatest of the fixed slopes, and w=H−h. Put d=min(ℓ−l). Thus l≤ℓ−d. Moving the edge down exposes support but makes the zero lower threshold and the odd lower guard more restrictive. In detail, the zero floor is W(a)R(a/2), where W(a)=(C−a)/(C−a/2)≤1 and the roof R increases as the edge decreases. The variable guard requires m(C−l(z))<z(C−a), with z=D+2m, so lowering l can only remove points under this clause. The other guard clauses do not use l. On all high sections the guard holds automatically. Keeping the full odd high sections therefore requires at least all deletions required for the edge ℓ−d. Compared with that uniform shift, the physical area can grow by at most

    (3/4) ∫[h,H] (ℓ−l−d) dn.

There are three lifts with area Jacobian 1/4. Clipping the moving edge by the physical box can only shrink the exposed width.

**Bounding the shape change.** At a minimizer z of ℓ−l, integrate the derivative from z in both directions. The integral above before the factor 3/4 is at most

    B(z) = ∫[h,z] (s−h)(g₊−ℓ′(s)) ds + ∫[z,H] (H−s)(ℓ′(s)−g₋) ds.

Its a.e. derivative is (z−h)(g₊−g₋)−w(ℓ′(z)−g₋). This is nondecreasing by concavity of ℓ. Hence only B(h) and B(H) need evaluating. The greater multiplied by 3/4 is less than 0.000072064076.

**Bounding every uniform comparison.** For d≤0, write V=∫[0,1/2](R₀−R_d) da. The two odd sections lose 2V in unguarded high area, while the zero section can gain at most ∫W(a)(R₀−R_d)(a/2)da≤2V from lowering its floor. A recovered low-guard section must have h<D+2m≤H. At zero shift its entire deleted area in the two physical odd sheets is below 0.000001731. There is no old-price deduction at zero shift. Including the previous shape term gives 0.296348128375 as an upper bound for all d≤0.

For 0≤d≤9/100 the high edge and old corner cost are unclipped. The exact scalar area and its necessary old deletion are given by the integration in [the uniform shoulder calculation](../outputs/Active-shoulder-price-of-a-lower-corner.md). On any interval [u,v] the required old deletions, the zero floor and the low-guard exclusion are monotone. Thus the area there is at most the computed upper bound at u plus 3w(v−u)/4. Rational bisection into 294 intervals, including the worst nonuniform shape term, gives the displayed upper bound.

For 9/100≤d≤ℓ(H), set x₀=A−1/2. Let n tend to H in the actual upper-left/lower-old midpoint family. The forced deletion has area at least

    P(d) = ∫[0,w] min(x₀+t, [d−ℓ(H)+ℓ(H−t)]₊) dt.

Indeed the lower old abscissa is 1/2+x and its level A+t. As the upper-left partner varies, the doubled-base deficiency covers (−x,ℓ(n−t)−x). It hits the open high section with left edge max(0,ℓ(n)−d) for any x below the displayed threshold. The physical abscissa ceiling is x₀+t on this interval. At d=9/100 the formula is the exact old price. For a.e. d its derivative is at least

    min(w,d/g₊) − [d−x₀]₊/(1+g₋).

To see this, restrict t to where t<d/g₊ and t>[d−x₀]₊/(1+g₋). The integrand is then strictly between zero and x₀+t, by g₋t≤ℓ(H)−ℓ(H−t)≤g₊t. New support in all three lifts grows at rate at most (3/4)min(w,(ℓ(H)−d)/g₋), since only levels with ℓ(n)>d can still grow. The first rate exceeds the second by at least 691485253/37221275000. Checking endpoints and the three possible breakpoints suffices because both bounds are piecewise affine. Guard and zero-floor changes can only remove area. Beyond ℓ(H) the high support has saturated in every section, while further displacements cannot reduce the required deletions or release the guard. This bounds the remaining shifts by the value at 9/100 plus the nonuniform allowance.

Passing to vanishing positive trim with fixed shifts preserves this upper bound. Almost every interior old-site obligation above has a witness with strict old, high-section and level inequalities, and the witness persists for small trim. Fatou's lemma bounds the liminf of the compulsory old loss from below. The per-sheet inequalities converge away from their boundary curves. At zero trim the score floor may equal the roof on an interval of abscissae, but their common graph still has planar area zero.

**COMPUTED.** Run `python work/phase27_nonuniform_barrier.py` from the project root. The [verifier](phase27_nonuniform_barrier.py) uses exact fractions throughout and the project's rational enclosures for the logarithms in scalar integrals. The [output](phase27_nonuniform_barrier.log) rounds each area upper bound upward to a trillionth. The numerical result bounds this class from above and does not identify its maximizer.

**COMPUTED, positive control.** For δ=(33/1024)g₋ use the shifts (δ−1/100000, δ, δ+1/100000) in anchor order 1/48, 3/32, 1/6. Retain each lower old site only when x+gᵢt>uᵢ for every shifted intercept uᵢ. This is sufficient, since ℓ(n−t)−l(n)≤maxᵢ(uᵢ−gᵢt). The deletion cost integrates the positive part of this affine maximum over 0<t<B−A. Its abscissa threshold is below x₀ for these small shifts. With trim 1/1000000000, the area is in [0.296865961611, 0.296865961663]. All 211 physical and score counterexample queries are unsatisfiable for this vector. The same [example script](phase27_nonuniform_example.py) also computes the change from moving each intercept individually using this sufficient old cut. Run `python work/phase27_nonuniform_example.py --rows` to reproduce its [results](phase27_nonuniform_example.log).
