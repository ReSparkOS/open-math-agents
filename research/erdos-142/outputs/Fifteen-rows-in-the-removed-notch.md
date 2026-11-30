# Fifteen rows rule out every height on part of the deleted notch

**LEAN-CHECKED.** There is an open quadrilateral occupying more than 6.67% of the removed 01 notch such that restoring even one of its points to the original finite joint-corner witness makes a squared-chord height impossible. The height is free to change on every retained point. The certified quadrilateral has area
\[
\frac{17084623187155120840734016605204017}{68221223636522112000000000000000000000000}.
\]
It contains the closed square with opposite vertices \((0.25045,0.96122)\) and \((0.25065,0.96142)\). This advances the earlier tier-order obstruction to an unrestricted-height obstruction on this region. [Earlier result](Restored-lifts-force-an-inversion.md)

For a restoration \(p\) in the open quadrilateral, translate the fifteen offsets in the certificate by \(p\), reducing modulo one. The offsets lie in \((\mathbb Z/34)\times(\mathbb Z/52)\), scaled by \(1/34\) and \(1/52\). One offset is zero. Each of the other fourteen points remains in its specified old or upper affine trapezoid of the actual finite witness. Membership throughout the quadrilateral follows from the listed rational half-planes. Every half-plane holds at all four vertices and is strict at the centroid.

Each of the fifteen rows has distinct endpoints and is a modular midpoint row. For a putative height \(h\), its inequality reads \(h(x)+h(z)-2h(y)\ge\|x-z\|^2>0\). Multiply the inequalities in certificate order by
\[
12,\ 7,\ 6,\ 4,\ 8,\ 6,\ 8,\ 4,\ 6,\ 4,\ 3,\ 2,\ 1,\ 6,\ 8.
\]
Thirteen retained sites belong to the three original polygon regions. One lies in the 10 lift of the earlier upper corner. The coefficient of each of the fifteen heights is then exactly zero. Their sum gives a contradiction. This proof also applies when every proper midpoint row is merely required to have strictly positive height gain.

Lean checks the unrestricted-height contradiction, the location in the notch, and the displayed rational lower bound for Lebesgue area. [Lean theorems](JointCornerNotchCycle.lean)

**COMPUTED.** The standalone checker reads the original affine cell coordinates and tests every modular equality, membership, cancellation and area in rational arithmetic. Run it from the repository root with Python and the script work/phase37_check_notch_cycle.py. The region outside the quadrilateral remains open to this particular test. [Certificate data](../work/phase37_notch_cycle.json) · [Exact checker](../work/phase37_check_notch_cycle.py) · [Replay transcript](../work/phase37_check_notch_cycle.log)
