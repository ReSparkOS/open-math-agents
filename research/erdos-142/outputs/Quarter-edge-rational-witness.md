# A rational inner witness at the quarter edge

**LEAN-CHECKED.** The witness consists of 36 open vertical trapezoids. Their total area is

\[
\theta=\frac{68168724685422274879585541960747}{230797771010019000000000000000000}
       =0.2953612783481477\ldots .
\]

The height comes from the quarter-edge tile with all four positive parameters equal to \(10^{-8}\). In the notation \(a=1-w_1\), \(b=1-w_2\), \(n=1/2-a-b\), keep the two single-bit copies of the full trimmed strip. Divide each copy at \(n=1/32\) and \(n=1/4\). Below the first division retain \(b>13n/25\). Above the second division retain \(n<a+1/8\). The old component is the union of the three polygons with sum cutoffs \(5/8,9/8,5/4\).

For the zero-bit copy let \(C=1/2+10^{-8}\), \(t=10^{-8}\). Its two score tests require the ordinate \(n\) to exceed

\[
 (1+t)\max(1/4,1/8+a/2)\frac{C-a}{C-a/2}.
\]

Divide \([0,3/8]\) into 18 equal parts. On each part the maximum has just one affine branch \(k(a)\), since \(a=1/4\) is a division point. Take a rational affine majorant \(r+sa\) of the active branch, and retain only the open region above that line within the physical roof. Each majorant has an exact quadratic certificate. Expanding \((r+sa)(C-a/2)-(1+t)k(a)(C-a)\) gives \(Qa^2+La+D\) with \(Q>0\) and \(4QD>L^2\). The denominator is positive throughout the region.

Clip the resulting polygons, lift each retained copy to physical coordinates, and split each polygon at its vertex abscissae. The formal area proof checks disjoint interiors, integrates each vertical trapezoid, and checks membership of every trapezoid in the tile supporting the height. The integer transfer then gives, for every sufficiently large \(N\),

\[
 r_3(N)\ge N\,2^{-2.652884\sqrt{\log_2 N}} .
\]

Lean 4.33.1 checked the area, the admissible height and the transfer to the Mathlib integer Roth number. The integer theorem uses only propositional extensionality, classical choice and quotient soundness. The exact transfer uses any coefficient strictly greater than \(2\sqrt{\log_2(1/\theta)}\).

The rational region generator and the independently typed, isolated Lean audit can be run from the research folder.

```sh
python work/phase22_joint_area.py
python work/phase22_joint_area_check.py
PIN=/path/to/pinned/project JOBS=3 bash work/phase19_check_shifted_cut.sh phase22_joint_clean.py
```

[Finite area and integer bound](QuarterEdgeArea.lean) · [Explicit coefficient](QuarterEdgeHeadline.lean) · [Height theorem](QuarterEdgeTile.lean) · [Physical row geometry](QuarterEdgeGeometry.lean) · [Exact generator](../work/phase22_joint_area.py) · [Independent area integral](../work/phase22_joint_area_check.py) · [Clean-build audit](../work/phase22_joint_clean.py)


