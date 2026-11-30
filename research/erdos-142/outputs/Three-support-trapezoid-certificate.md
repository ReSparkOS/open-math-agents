# An inner area certificate for three supporting lines

**LEAN-CHECKED.** For all sufficiently large positive integers \(N\), Mathlib's \(r_3(N)\) satisfies
\[
r_3(N)\ge N\,2^{-2.6495327\sqrt{\log_2 N}}.
\]
The proof uses the explicit window below and the bounded-height integer transfer. [Integer theorem](ThreeSupportHeadline.lean) · [Transfer](ThreeSupportArea.lean)

**LEAN-CHECKED.** At \(d=13/42\), \(L=8/13\), \(\xi=1/98\), and trim \(10^{-9}\), the rational window has area
\[
\theta=
\frac{95751238966061683053911297576110723220807997441685317665438504926790136603260445310054541835512299038469389682359762953454180972550309}
{323186942918065055738268581232125705716962297143178866557368226394421686766491935711747562618873543010714596760909684000000000000000}.
\]
The three supporting lines touch the old boundary profile at \(1/48,3/32,1/6\). Decomposing 59 rational polygons along vertical edges gives 88 open trapezoids. The Lean proof computes their union's Lebesgue area directly from their 528 rational parameters. [Exact witness and measured area](ThreeSupportWindow.lean)

**PROVED ON PAPER and LEAN-CHECKED.** A vertical trapezoid consists of the points with \(l<x<r\) and \(mx+b<y<Mx+B\). Its area is
\[
\frac{r-l}{2}\left[(M-m)(l+r)+2(B-b)\right].
\]
The lower boundary lies below the upper boundary throughout the horizontal interval whenever it does so at both endpoints. Two trapezoids are disjoint if their open horizontal intervals are disjoint, or one trapezoid's upper boundary is at most the other's lower boundary at both endpoints of their common interval. Each comparison uses rational arithmetic. Lean proves this test implies disjointness of the actual sets in \(\mathbb R^2\), then checks all 3,828 pairs with its kernel. The same proof applies to any finite list of rational trapezoids satisfying the test. [General volume theorem](RationalTrapezoidMass.lean)

**COMPUTED.** The decimal approximations are \(\theta\approx0.2962719907602725\) and \(2\sqrt{\log_2(1/\theta)}\approx2.64953267804\). On each curved section the generator uses a rational upper tangent for the score threshold. For each clipped lower corner it uses rational lower tangents to all active guards. Lean checks that every point of the window satisfies the original physical tile predicate. [Physical inclusion theorem](ThreeSupportInner.lean) [Polygon and area generator](../work/phase23_piecewise_witness.py) · [Inclusion proof generator](../work/phase23_piecewise_inclusion.py)
