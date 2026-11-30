# A paired slant and a smaller denominator improve the variable cut

**LEAN-CHECKED.** An explicit union of 74 open trapezoids inside the tile has exact Lebesgue area
\[
\frac{17861847927463901029561156307448712867975723329817228437867}
     {60292142505394371636713116003818109140992000000000000000000}
  >0.2962549.
\]
For every sufficiently large integer \(N\), this gives \(r_3(N)\ge N\,2^{-2.6495952\sqrt{\log_2 N}}\). Lean verifies disjointness, inclusion, the area, and the integer transfer using the bounded height of the containing tile. [Finite area proof](SlantCutArea.lean) · [Integer theorem](SlantCutHeadline.lean) · [Build transcript](../work/phase23_slant_headline_lean.log)

**PROVED ON PAPER, with exact real-algebraic and rational checks.** A fixed positively trimmed tile has area
\[
  0.29625625078 < \theta <0.29625628328.
\]
The lower endpoint exceeds the previous exact limiting area by more than \(0.0000112165\). Its coefficient satisfies \(2.6495904155<2\sqrt{\log_2(1/\theta)}<2.6495905351\). This narrower coefficient interval uses rational bounds for the full tile's curved area, together with its Lean-checked bounded height. [Previous limiting area](Exact-area-at-the-variable-cut.md) · [Height theorem](SlantCutTile.lean)

## Physical set

Write \(A=67/112, B=123/112, c=191/160, L=49/80, h=173/560, T=11/112, D=107/560, H=453/1120, K=239/2240\). Set \(\xi=1/256\), \(C_0=L-\xi\), and \(e=10^{-9}\), \(C=C_0+e\). At upper old level \(s=x+y\), use
\[
 \tau(s)=\xi[11/20+(9/8)\,2(c-s)].
\]
Inside \((0,1)^2\) with \(s<c\), retain any of the following three open old pieces.

* \(x>1/2,\quad A<s<B\).
* \(x>1/2,\quad s>B+e,\quad y<1/2-\tau(s)\).
* \(x<1/2,\quad y>1/2,\quad s>B+e,\quad s+x>3/2+e-\tau(s)\).

Put \(b_0=T+\tau(B)\) and \(g=1-2(9/8)\xi\). A new base \((a,n)\) has \(0<a<1/2,\ e<n<H,\ b=L-a-n>0\), and either \(n<h\) or \(a>b_0+g(n-h)\). Its physical site on tag \((i,j)\) is \(((1-a+i)/2,(1-b+j)/2)\). For \(z=D+2n\), retain the base only when at least one guard holds:
\[
 n>K,\qquad nC_0<z(C_0-a),\qquad
 z>h\quad\hbox{and}\quad n[C_0-b_0-g(z-h)]<z(C_0-a).
\]
Install tags 10 and 01 everywhere in this base. Define the physical upper edge
\[
 U(a)=\min\{L-a,H,h+\max(0,(a-b_0)/g)\}.
\]
Also install tag 00 where \(n(C-a/2)>(1+e)U(a/2)(C-a)\). Tag 11 is absent.

Moving the right old wall below \(y=1/2\) restricts the dangerous mixed returns, while the left wall receives exactly the same old cross-sectional width. This permits \(C<L\). On the descending physical edge \(U(a)=L-a\), the ratio \(U(a)/(C-a)\) now increases with \(a\). The zero tag can consequently occupy positive area beyond the former cutoff \(a=2(L-H)\).

## Height and row verification

**COMPUTED.** The [real-polynomial checker](../work/phase23_slant_rows.py) enumerates the physical modular carries and tag choices, and also verifies the reduced score inequalities. It rejects every counterexample to these facts over the entire continuous open tile.

* No old site coincides with a new lift or supplies a pair of old endpoints with a new midpoint. Three new sites in a row have matching endpoint tags and an ordinary midpoint in base coordinates.
* For a mixed row with odd new endpoint \((a_e,n_e)\), new middle \((a_m,n_m)\), and old partner \(p\), we have \(n_e>2n_m\). For \(s_p>B\), \(n_e(C_0-a_m)\ge n_m(C_0-a_e)\). For \(s_p<B\), \(n_e>D+2n_m\), \(n_m<K\), and the guard gives the same inequality. Moving the denominator from \(C_0\) to \(C_0+e\) yields \(n_e/(C-a_e)\ge(1+e)n_m/(C-a_m)\).
* For a mixed row with zero endpoint, \(a_m<a_e/2\). The entire roof ratio \(U(a)/(C-a)\) is increasing, including the physical edge, so the zero score condition gives the same root gain. The checker also rejects any zero-score site at level \(n\le K\).
* The old levels have nonnegative total carry; when the carry is zero and the endpoint levels differ by less than \(e\), the folded first coordinate supplies the required squared-chord residual. The quarter cut in this folded-square algebra comes from the existing old-height proof. [Old-height formula](VariableCutOldHeight.lean) · [All query outcomes](../work/phase23_slant_rows.log)

**PROVED ON PAPER.** Keep the old height \((24/e^2)s^2+6(x\bmod 1/2)^2\); the two old-row tests are precisely its geometric inputs. For the new rank take \(J=(C-a)[n/(C-a)]^k\), \(k=20{,}000{,}000{,}000\). Positivity of \(C-a\) and the perspective of the convex function \(v^k\) give convexity between new ordinary midpoints. Mixed returns have \(J_e/J_m\ge[(C-1/2)/C](1+e)^k>5/2\), using \((1+e)^k\ge1+ke\).

Let \(M\) be an upper bound for the old height, \(A_*=2M+3\), \(j_*=(C-1/2)(e/C)^k>0\), and \(D_*=2(A_*+6)/j_*\). Give a new site of doubled base \(w=(1-a,1-b)\) height \(A_*+D_*J+\|w\|^2\). The rank is bounded above because \(a<1/2\) and \(n<H\). At a new ordinary midpoint the squared norm pays the physical chord, since the endpoint tags agree. A mixed row with a new midpoint earns at least \(D_*j_*/2-A_*-4\ge2\), enough for any physical squared chord in the unit square. At an old midpoint one new endpoint suffices by the offset, and all-old rows have already been checked. These pieces are measurable. Thus the usual bounded-height transfer gives height cap \(O(m^2)\) on a side-\(m\) grid and the eventual integer lower bound with explicit coefficient \(2.64959054\). The mesh-independent constants can be very large. [General integer transfer](PlanarTileIntegerBound.lean)

## Certified measure

**COMPUTED with rational bounds.** The old upper level has total width \(1/2-e\); the opposite wall shifts cancel exactly. Let \(I=\int_0^{1/2}U(a)\,da\), integrating the four affine pieces directly. At \(e<n<K\) the corner removes horizontal width \([1/2-C_0+n(C_0-E)/(D+2n)]_+\), with \(E=0\) below \((h-D)/2\) and \(E=b_0+g(D+2n-h)\) above it. On each of the two intervals, \(n/(D+2n)\) increases and \(C_0-E\) decreases. Exact endpoint bounds on 16,384 subintervals per piece enclose the unscaled removal between \(0.0000258481866372959\) and \(0.0000259130661027548\). Each odd sheet then has unscaled area \(I-e/2\) less this removal.

For tag 00 integrate the signed width \(U(a)-(1+e)U(a/2)(C-a)/(C-a/2)\). Replacing negative widths by zero adds at most \(eH/2\) in total since \(U(a)/(C-a)\) is increasing. Its lower boundary exceeds the cutoff \(K\) whenever the zero sheet is present. Each linear-roof integral uses only rational operations and a logarithm of a positive rational, enclosed by the positive inverse-hyperbolic-tangent series. The lift divides every new area by four. The verifier also brackets the coefficient and checks the mixed amplification factor. [Rational area checker](../work/phase23_slant_area.py) · [Area and coefficient transcript](../work/phase23_slant_area.log)
