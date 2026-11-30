# A smaller deletion at the lower edge of the planar strip

**PROVED ON PAPER and COMPUTED.** The preceding construction discarded a triangle of possible middle points. Accounting for the height of the opposite endpoint gives the precise curved boundary for the limiting score. Two straight lines already give a finite rational tile of area
\[
 \theta_f=\frac{109060340218101369990355473501035693}{370513931025438720000000000000000000}
 >0.2943488249.
\]
This exceeds the previous *limiting* area, which is less than \(0.2943438145591944\). The sets constructed here give lower bounds for \(r_3(N)\). Its asymptotic order remains open. [Previous proof and normalization](Raised-strip-with-corner-deletion.md) · [Rational polygon generator](../work/phase22_corner_write.py)

## Which middle points must be removed?

**PROVED ON PAPER.** Keep the same old bottom and divider as in the preceding proof. Write \(H=1/4\), \(L_0=43/96\), \(d=19/96\), and \(0<\delta\le1/64\). The cap is \(c=245/192-\delta/2\), strip height \(h=H+\delta\), \(L=L_0+\delta\), and \(D=H-\delta\). The doubled-base coordinates satisfy \(a+b+n=L\). The one-bit lifts \(10,01\) can have a mixed row in which a lower-old point and a new endpoint of level \(e\) return to a new middle of level \(m\). Its exact inequalities include \(e>D+2m\) and \(0<m<\delta\). [Physical row tests over the full parameter interval](../work/phase21_mixed_corner_referee.py)

The finite root score is \(F=n/(C-a)\) with \(C=L+u\), \(u>0\). Let \(\overline C\ge(1+t)C\) with \(t>0\). On every tag retain a middle if
\[
 m>\delta\quad\hbox{or}\quad
         \overline C m<(D+2m)(m+b).
\]
On a low return the second condition guarantees \(F(e)>(1+t)F(m)\), since \(F(e)> (D+2m)/C\) and \(F(m)=m/(u+m+b)\). All other mixed comparisons and all-new convexity use the same arguments as the preceding tile. The old points merely lose a top strip and inherit the old height.

In the zero-trim limit the precise low-middle deletion is \(0<m<\delta,\ 0<b<mL/(D+2m)-m\). If all high one-bit endpoints remain, a low middle strictly inside this deleted set cannot pass the limiting score \(n/(L-a)\). Indeed take an endpoint of tag \(10\), with \(a_e\) tending to zero and \(n_e\) tending down to \(D+2m\). Its old partner has coordinates \(1-a_m+a_e/2,\ 1/2-b_m+b_e/2\) and level \(c+m-n_e/2\), just below the old divider. Since \(m<\delta\), the high endpoint is strictly below \(h\); for such a small \(b_m\), the two displayed old coordinates lie in the unit square with first coordinate above \(1/2\). The endpoint score approaches \((D+2m)/L\), below the fixed middle score. The zero patch stays clear of this corner by \(a<2d\): for these parameters \(L/(D+2m)-1<1\), so every deleted point has \(a\ge L-2\delta>2d\). These statements concern retention of high endpoints and this designated score.

## Positive margins and 51 physical trapezoids

**LEAN-CHECKED.** Choose \(\delta=1/80\), so \(c=1219/960,\ h=21/80,\ D=19/80,\ L=221/480\). Take \(\overline C=73667/160000\), and \(\varepsilon=\eta=u=t=10^{-8}\). The physical geometry and the bounded measurable height satisfy the full ordinary squared-chord inequality on every modular row. The old height, the \(5/2\) mixed rank factor, the equal-tag endpoint identity and the \(O(m^2)\) integer grid-height cap carry over exactly as in the preceding proof. [Geometry](OptimizedCornerGeometry.lean) · [Height](OptimizedCornerTile.lean)

**COMPUTED.** Split the low-middle range in half. On each half, let \(r\) be its midpoint and retain points where \(m+b\) exceeds
\[
 \overline C\frac{D m+2r^2}{(D+2r)^2}.
\]
This is an affine majorant of \(\overline C m/(D+2m)\). After multiplication by the positive denominators, the excess has numerator \(2\overline C D(m-r)^2\). For the zero tag, split \(0<a<2d\) into 32 equal bins and use outward-rounded tangent lines to the concave threshold \((1+t)h(C-a)/(C-a/2)\). Intersect each old or new piece with its linear boundaries and split at its physical horizontal-coordinate vertices. Exact integration of the resulting disjoint trapezoids yields \(\theta_f\). The rational generator and the Lean witness explicitly describe the same 51 trapezoids. [Finite witness](OptimizedCornerArea.lean) · [Generator](../work/phase22_corner_write.py)

## Best displacement with the original old bottom and divider

**PROVED ON PAPER and COMPUTED.** For the unrestricted curved deletion, first let \(\varepsilon,\eta,u,t\) decrease to zero and \(\overline C\downarrow L\) with the score-margin conditions satisfied. Each tile has fixed positive parameters before the integer scale increases. Bounded convergence applies since the defining boundaries have zero area. The physical loss across both one-bit sheets is
\[
 E(\delta)=\frac12\int_0^\delta\left[\frac{mL}{D+2m}-m\right]\,dm
 =\frac{L\delta}{4}-\frac{LD}{8}\log(h/D)-\frac{\delta^2}{4}.
\]
The old area and the full two one-bit areas still sum to \(7/24-3/8192\). The zero-sheet area is
\[
 Z(L)=\tfrac12 L(L-d)\log(L/(L-d))-\tfrac12Ld+\tfrac38 d^2.
\]
Hence the limiting area is \(7/24-3/8192+Z(L)-E(\delta)\).

This function is strictly concave on the stated displacement interval. Indeed \(Z'(L)=(2L-d)\log(L/(L-d))/2-d\); differentiating again gives a negative value by \(\log z<(z-1/z)/2\) for \(z>1\), as follows by differentiation at \(z=1\). Meanwhile
\[
 E'(\delta)=d\delta/(4h)+(L-D)\log(h/D)/8
\]
is strictly increasing. Rational logarithm enclosures put the unique maximizing displacement between \(0.01257\) and \(0.01258\) and its area between \(0.2943500626\) and \(0.2943500627\). At the rational displacement chosen for the finite witness, the limiting area lies in \((0.29435006134811,0.29435006134813)\). These larger limiting bounds use the integral; the finite polygon witness has its own independently specified area. [Exact area and derivative referee](../work/phase22_corner_optimum.py)
