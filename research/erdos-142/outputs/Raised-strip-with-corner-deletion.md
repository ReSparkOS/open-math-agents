# A raised strip with a triangular corner removed

**LEAN-CHECKED.** For all sufficiently large integers \(N\),
\[
 r_3(N)\ge N\,2^{-2.656728\sqrt{\log_2 N}}.
\]
A fixed planar tile with 21 rational trapezoids and area \(143620201448116436889630353/487975792824000000000000000>0.29431829\) gives a strictly smaller coefficient than the archived shifted tile. The Lean kernel verified its area, bounded measurable height, the strict coefficient comparison and the eventual inequality for \(\mathrm{rothNumberNat}(N)\). [Rounded integer bound](RaisedStripHeadline.lean) · [Exact coefficient and comparison](RaisedStripArea.lean) · [Height](RaisedStripTile.lean) · [Row geometry](RaisedStripGeometry.lean)

**PROVED ON PAPER and COMPUTED.** A finer fixed choice of rational rectangles gives an admissible tile of area at least
\[
 \theta_{\rm fin}=\frac{132453825611269}{450000000000000}>0.2943400.
\]
Six polygonal zero-tag pieces using exact tangent coefficients instead of the rectangles give area above \(0.2943184190\). The Lean witness uses six lines rounded outwards to millionths. These area bounds exceed the previous limiting area, which is less than \(0.2943146140666602\). At the same displacement, letting the trims tend to zero gives a lower-bound coefficient \(2\sqrt{\log_2(1/\theta_\infty)}\), with \(0.2943438145591940<\theta_\infty<0.2943438145591944\). The true order of \(r_3(N)\) remains open. [Previous construction](Sliding-old-sum-boundaries.md) · [Exact referee](../work/phase21_mixed_corner_referee.py)

## Physical tile

**PROVED ON PAPER.** Write \(s=x+y\), \(A_0=125/192\), \(B_0=221/192\), and \(c_0=245/192\). For a displacement \(0<\delta\le1/64\) put
\[
 c=c_0-\delta/2,\quad h=1/4+\delta,\quad L=3-2c=43/96+\delta,\quad
 d=L-h=19/96,\quad D=2(c-B_0)=1/4-\delta .
\]
The numerical certificates use \(\delta=1/96\), giving \(c=61/48,\ h=25/96,\ L=11/24,\ D=23/96\). The old points belong to \((0,1)^2\), have \(s<c\), and satisfy one of

1. \(x>1/2,\quad A_0<s<B_0\).
2. \(x>1/2,\quad y<1/2,\quad B_0+\varepsilon<s\).
3. \(x<1/2,\quad y>1/2,\quad B_0+\varepsilon<s,\quad 2x+y>3/2+\varepsilon\).

For the new points use doubled bases \(w=(1-a,1-b)\), with \(a,b>0\) and \(\eta<n=L-a-b<h\). A tag \((i,j)\) gives the physical point \((w+(i,j))/2\). Keep the two one-bit tags \(10,01\) except where \(n\le\delta\) and \(b\le n\). For tag \(00\), let \(C=L+u\) and retain the patch
\[
 0<a<2d,\qquad (1+t)h(C-a)<n(C-a/2).
\]
Any measurable subset of the patch works. The deleted corner misses it: \(n\le\delta,\ b\le n\) implies \(a\ge L-2\delta>2d\). Thus one may impose the corner deletion on all three tags. The old set is disjoint from every new lift. Every physical new point recovers its doubled base via the coordinatewise doubling map modulo one. [Kernel-checked geometry for \(\delta=1/96\)](RaisedStripGeometry.lean)

## Midpoint certificate

**LEAN-CHECKED at \(\delta=1/96\); COMPUTED throughout the stated displacement interval.** A physical row \(x,y,z\) means \(x+z-2y\in\mathbb Z^2\), with middle \(y\). Two old endpoints have no new middle. If all three points are new, their base coordinates satisfy the ordinary midpoint equality, and the two endpoint tags coincide. For a row with one old endpoint \(p\), new endpoint \(e\) and new middle \(m\), write \(n_e,a_e,b_e\) and \(n_m,a_m,b_m\) for their base coordinates. A zero-tag endpoint gives \(2a_m<a_e\). With a one-bit endpoint the following alternatives cover every row:

* \(n_e>2n_m\) and \(b_e<2b_m\).
* \(n_e>D+2n_m\) and \(n_m<\delta\). Retention of the middle then gives \(b_m>n_m\).

The second case is the reason for the deletion. It corresponds to an old partner in the lower band: on such a return \(s_p=c+n_m-n_e/2<B_0\). The new endpoint lies near the top of the strip while the new middle lies near its bottom. The linear certificates check the unrestricted integer carries in both physical coordinates. They also allow the zero tag throughout \(a<2d\) while checking the geometry. [Lean source](RaisedStripGeometry.lean) · [Independent real-linear query systems](../work/phase21_mixed_corner_referee.py)

**PROVED ON PAPER.** Fix \(\varepsilon=\eta=u=t=10^{-8}\) and \(k=28\cdot10^8\). Define
\[
 F(w)=\frac{n}{C-a},\qquad J(w)=(C-a)F(w)^k .
\]
Each mixed return has \(F(e)\ge(1+t)F(m)\).

* In the first one-bit case put \(v=n_e-2n_m>0\). The inequality on \(b\), together with \(a+b+n=L\), gives \(2a_m-a_e\le L+v\). Therefore
  \[
  n_e(C-a_m)-n_m(C-a_e)\ge n_m u+v(C-a_m-n_m)\ge n_m u.
  \]
  The claimed margin follows from \(tC<u\).
* In the second case \(F(e)>D/C\) and \(F(m)=n_m/(u+n_m+b_m)<1/2\). The rational constants satisfy \(2D>(1+t)C\).
* At a zero endpoint, its patch inequality gives \(F(e)>(1+t)h/(C-a_e/2)\). The denominator for the middle is larger than \(C-a_e/2\), and its level is below \(h\).

Each \(C-a\) lies between \(u\) and \(C\). Bernoulli's inequality gives \((1+t)^{10^8}\ge2\), and \((u/C)2^{28}>5/2\). Hence \(J(e)\ge(5/2)J(m)\) in every mixed return. On an all-new row, \(2J(m)\le J(e)+J(f)\) by convexity of the perspective of the power function on nonnegative arguments. The ordinary midpoint equality holds for both \(a\) and \(n\). [Formal convexity and amplification inequalities](CriticalCutRank.lean)

## A single bounded physical height

**LEAN-CHECKED at \(\delta=1/96\).** On old sites use the archived \(H_0=24s^2/\varepsilon^2+6(x\bmod(1/2))^2\), bounded between zero and \(M=96/\varepsilon^2+2\). Since the cap \(c\) decreased and the other old constraints stay fixed, the archived squared-chord inequality applies. Let
\[
 j_0=u(\eta/C)^k,\quad U=2M+3,\quad V=2(U+5)/j_0,\qquad
 H_{\rm new}(w)=U+VJ(w)+\|w\|_2^2/2 .
\]
The definitions give \(j_0\le J\le C\). The poles of \(F\) lie outside the strip. All heights are measurable and bounded on their respective pieces, and every lift of one doubled base has exactly the same height. For the physical chord \({\cal D}(x,z)=\|x-z\|_2^2\le2\), every row satisfies \(H(x)+H(z)-2H(y)\ge{\cal D}(x,z)\):

1. For an **old middle**, the all-old case is the archived theorem. If either endpoint is new, the second difference is at least \(U-2M=3\), since the other endpoint height is nonnegative.
2. For a **new middle and two old endpoints**, the row geometry excludes the row.
3. For a **new middle and one old endpoint**, \(J(e)-2J(m)\ge j_0/2\). The height difference is at least \(-U+Vj_0/2-2=3\), since the base energy lies in \([0,1]\).
4. For **three new points**, the old/new offset cancels and convexity supplies a nonnegative rank difference. The base-energy difference equals \(\|w_e-w_f\|^2/4={\cal D}(x,z)\), because the endpoint tags agree. This includes repeated endpoints and all choices of the middle tag.

On an \(m\)-mesh, distinct endpoints have physical squared distance at least \(m^{-2}\). The integer height \(\lfloor4m^2H\rfloor\) retains a strict gain on such rows; for equal endpoints the original inequality says \(H(x)\ge H(y)\) and flooring preserves that order. Its cap is \(O(m^2)\) with all tile parameters fixed, equivalently exponent one relative to a two-dimensional alphabet of size \(m^2\). The bounded measurable physical height itself is the input to the integer transfer. [Archived old height](ShiftedCutOldHeight.lean) · [Planar-to-integer transfer](PlanarTileIntegerBound.lean)

## Physical area, finite certificate and limits

**PROVED ON PAPER and COMPUTED.** The change of variables from \((a,n)\) to one physical lift has absolute Jacobian \(1/4\). Between \(c\) and \(c_0\) the untrimmed old set has horizontal slice length \(3-2s\). Indeed throughout this range \(s>5/4\), and the two upper pieces each have width \(3/2-s\). The lost old area is \((L^2-L_0^2)/4\), \(L_0=43/96\). The enlarged pair of complete one-bit sheets gains exactly that amount since its area is \((L^2-d^2)/4\) and \(d\) is fixed. The archived sum of those five untrimmed areas, \(7/24-3/8192\), is therefore preserved before the corner deletion. The corner \(0<n<\delta,\ 0<b<n\) costs \(\delta^2/4\) across the two sheets. At positive trims both old boundary strips together cost at most \(2\varepsilon\), by integrating in \(y\) for each \(x\); the lower trim on the two one-bit sheets costs at most \(L\eta/2\). [Archived rational polygon calculation](../work/phase19_shifted_area.py)

For a fixed certificate divide \(0<a<2d\) into 10,000 equal intervals \((l,r)\). Use the interior of the rectangle with lower height \(\max(\eta,(1+t)h(C-l)/(C-l/2))\) and upper height \(\min(h,L-r)\), discarding empty rectangles. The threshold decreases in \(a\), so each lies in the stated patch. The checker rounds each physical rectangle area down to a multiple of \(10^{-14}\), then sums them and subtracts the preceding losses. This gives the rational bound \(\theta_{\rm fin}\) above. For the six-cell certificate it uses the tangent at the midpoint of each of six equal intervals; the threshold is concave, hence these affine majorants give inner trapezoids and triangles. All the inputs and area sums are rational. [Executable certificate](../work/phase21_mixed_corner_referee.py)

For the limiting certificate let the four trims tend to zero, for example at a common rate. For each positive trim choose a sufficient finite \(k\) and then a finite height bound. The zero patch approaches \(h(L-a)/(L-a/2)<n<\min(h,L-a)\) for \(0<a<2d\). Piece boundaries have measure zero and bounded convergence applies. Splitting the elementary integral at \(a=d\) gives
\[
 \theta_\infty=7/24-3/8192-\delta^2/4+
 \{2L(L-d)\log[L/(L-d)]-2Ld+3d^2/2\}/4 .
\]
The checker encloses the logarithm using the positive atanh series with its geometric tail. For each fixed positive tolerance choose the tile first and then apply the archived transfer as the integer endpoint \(N\) tends to infinity. This proves \(r_3(N)\ge N\,2^{-(2\sqrt{\log_2(1/\theta_\infty)}+o(1))\sqrt{\log_2N}}\). The finite and limiting area calculations are independent of the old height and are currently certified by exact arithmetic and the displayed integration. [Integer transfer](PlanarTileIntegerBound.lean) · [Area and geometry checker](../work/phase21_mixed_corner_referee.py)

## Reproduction

From a Lake project with Lean 4.33.1 and Mathlib commit \(\texttt{0df444a360eaa60ab8c11dca51a86af692955474}\), use the pinned build driver with the raised-strip audit:

    bash /path/to/research/erdos-142/work/phase19_check_shifted_cut.sh phase21_mixed_clean.py

The driver builds the transitive closure in an empty directory, checks the printed axioms, and independently elaborates the exact coefficient comparison and integer bound with their rational areas written out. Run \(\texttt{python work/phase21_mixed_corner_referee.py}\) for the real-linear checks and larger numerical bounds. Run \(\texttt{python work/phase21_mixed_write_finite.py}\) to regenerate the finite Lean witness from rational polygon inequalities. [Clean-build scope audit](../work/phase21_mixed_clean.py) · [Finite witness generator](../work/phase21_mixed_write_finite.py)
