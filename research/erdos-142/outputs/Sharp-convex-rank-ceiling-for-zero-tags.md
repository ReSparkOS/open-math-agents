# A convex rank attains the two-return geometric ceiling

**PROVED ON PAPER.** Keep both one-bit sheets of the planar construction on a full strip, and allow a positive bounded convex rank on the doubled base. Require a fixed gain factor \(\kappa>1\) on every actual mixed return. A two-step exclusion using the old tile gives an area ceiling for the zero-tag sheet. A convex perspective centered at the extremal reachable point attains this ceiling as a supremum. At the cut \(c=5/4\), upper level \(h=1/3\) and any lower level \(0<\eta<1/12\), the optimal physical area of the zero-tag sheet is

\[
 Z=\frac5{96}\log(5/3)-\frac7{288}
   =0.00229994568225645919\ldots .
\]

This theorem allows arbitrary positive convex ranks, and its exhibiting rank uses the shifted numerator \(n-\ell\). Its upper bound also applies to any number of the earlier unshifted perspective scores. It does not bound height constructions that omit the convex-rank return criterion or change the old tile. [Old tile and coordinate conventions](Seven-polygon-lower-bound.md)

## Parameters and actual returns

**PROVED ON PAPER.** Suppose \(c\ge5/4\), \(L=3-2c>0\), \(0<\eta<h\le L-1/6\), and the positive old trim \(\epsilon\) satisfies \(7/6+\epsilon<c\). Write \(D_\eta=\{a,b>0,\ n=L-a-b,\ \eta<n<h\}\), \(d=L-h\), \(g=c-7/6\), and \(\ell=h/2-g\). Keep the three old polygons with the ordinary cutoff \(c\) and both one-bit sheets over \(D_\eta\). A zero endpoint \(q=(a,n)\) returns to a middle \((A,m)\) if its physical row has its other endpoint in the old set. At such a middle both one-bit tags are already available.

For a zero endpoint, the old point in ordinary coordinates is \(p=(1/2-A+a/2,1/2-B+b/2)\), where \(B=L-A-m\). There is no wrap because every base coordinate is in \((1/2,1)\). Its ordinary level \(c-1/2+m-n/2\) lies below \(7/6\) since \(h\le17/6-2c\) and \(c\ge5/4\). Its first coordinate must exceed \(1/2\), giving \(A<a/2\). Conversely put \(s=\min(a/2,d)\). Actual one-bit middles can approach \(U=(s,h)\) from below in both coordinates. The old point has \(p_x>1/2\), ordinary coordinates in \((0,1)\), and level tending to \(c-1/2+h-n/2\), strictly between \(2/3\) and \(7/6\).

For either one-bit endpoint \(e=(A,m)\), every return to \(r=(a',n')\) has \(n'<m/2\), since its old partner has ordinary level \(c+n'-m/2<c\). A decrease of one wrap would give a level below \(c+h-1\le 7/12\), and an increase would exceed the old cap. If the partner is old-lower, its level below \(7/6\) forces \(n'<m/2-g<\ell\). If it is old-upper, \(b_e<2b'\), with \(b'=L-a'-n'\) and \(b_e=L-A-m\). For tag 10 the ordinary old partner is

\[
       p_x=1-a'+A/2,\qquad p_y=1/2-b'+b_e/2.
\]

The first coordinate wraps and exceeds \(1/2\), so the old-upper partner must have \(p_y<1/2\). For tag 01 it is the second coordinate that wraps, requiring \(b'>b_e/2\). These yield the asserted inequality.

## Convexity excludes the region under a chord

**PROVED ON PAPER.** Assume \(\eta<\ell\), set \(K=L-\ell\), and let \(W=(K,\ell)\). From a one-bit endpoint approaching \(U\) use tag 10. It has actual old-lower returns with middles tending to \(W\). Take \(m_e\uparrow h\), then \(n'\uparrow m_e/2-g\) from below and \(b'\downarrow0\); their old level approaches \(7/6\) from below. The old coordinates above are strictly between zero and one with \(p_x>1/2\), since \(a'\) tends to \(K>s/2\) and \(K<L\le1/2\).

From the same near-\(U\) endpoints, for every \(m_0\in(\eta,\min(n,\ell))\) the middle \((a,m_0)\) is also possible when \(a+m_0<L\). Its old level tends to \(c+m_0-h/2\), between \(2/3\) and \(7/6\). The first coordinate lies in \((1/2,1)\) as \(a>s/2\). The second is positive since \(b'<L\le1/2\), and is below one since \(b_e<L\le1/2\).

If \(a<K\), the chord \(UW\) at abscissa \(a\) has height

\[
     H_\ell(a)=h-(h-\ell)\frac{a-s}{K-s}.
\]

For \(n<H_\ell(a)\), \(q\) lies in the interior of the triangle formed by \(U,W,(a,m_0)\). The same is true for close enough actual descendants, so there is no need to assign boundary values to a convex rank. Each descendant has rank at most \(J(q)/\kappa\) after at least one return, contradicting convexity and \(J(q)>0\). For \(a\ge K\) the physical range already gives \(n<\ell\), so the second-step middle \((a,n)\) itself gives a cycle. For \(2d\le a<K\), \(s=d\) and \(H_\ell(a)=L-a\), excluding the full vertical section. Equality on the chord does not affect area.

## Attainment by a shifted perspective

**PROVED ON PAPER.** For an integer \(k\ge2\) take

\[
  J_k(a,n)=
   \begin{cases}
    (K-a)\left((n-\ell)/(K-a)\right)^k,&n>\ell,\\
    0,&n\le\ell.
   \end{cases}
\]

It is convex on the entire strip, including \(a\ge K\). Indeed it is the supremum over \(z\in[0,1]\) of the affine functions \(kz^{k-1}(n-\ell)-(k-1)z^k(K-a)\). On \(n>\ell\) the maximum occurs at \(z=(n-\ell)/(K-a)\in[0,1]\). On \(n\le\ell,\ a\le K\) every support is nonpositive; on \(a>K\) use \(n-\ell\le K-a<0\) to reach the same conclusion. The zero support at \(z=0\) is available.

Put \(f=(n-\ell)/(K-a)=(n-\ell)/(n-\ell+b)\) above level \(\ell\). On an odd return to a middle with \(n'>\ell\) the old partner must be upper, and \(m>2n'\), \(b_e<2b'\). Hence \(f_e\ge f_r\) and

\[
 \frac{J_k(e)}{J_k(r)}
   =\frac{m-\ell}{n'-\ell}\left(\frac{f_e}{f_r}\right)^{k-1}>2 .
\]

At middles \(n'\le\ell\) the required rank on the right is zero. The independent convex function \(n^2\) gains a factor at least four on every odd return. Thus \(\max(\varepsilon_k n^2,J_k^2)\) gives gain at least four on all odd returns with a positive uniform floor, for any \(\varepsilon_k>0\). At the baseline parameters \(J_k\) itself gains at least three whenever the middle score is positive.

For a zero endpoint, every allowed middle has \(J_k(r)\le J_k(U)\). If \(A\le s\) this follows from monotonicity in \(A,m\) above level \(\ell\). Otherwise \(s=d\); use \(f_r\le1\) to get \(J_k(r)\le(m-\ell)_+\le h-\ell=J_k(U)\). The inequality \(n>H_\ell(a)\) for \(a<\min(2d,K)\) says exactly \(f_q>f_U\). On any compact subset of this open upper region, \(f_q/f_U\) is uniformly greater than one and the denominators are bounded away from zero. For sufficiently large fixed \(k\), \(J_k(q)^2\ge(5/2)J_k(U)^2\). Choose \(\varepsilon_k>0\) sufficiently small that \(J_k(q)^2\) also pays for \((5/2)\varepsilon_k h^2\) on that compact set. The perspective and the quadratic are convex and bounded, so this delivers the required common rank. Compact subsets exhaust the area. Raising to a further positive integer power provides any larger fixed target factor. The affine support formula can also be restricted to a finite sufficiently fine mesh on each compact approximation, with strict margins. Alternatively the displayed clipped perspective is already an explicit single convex function.

The old proof of squared Euclidean gain then applies using the old offset and a fixed multiple of this rank, since every mixed return has gain factor at least \(5/2\), every new endpoint is in the same doubled strip, and all-new rows have an ordinary base midpoint. The positive lower cutoff \(\eta\) supplies a strictly positive floor for the rank. Each fixed construction has a bounded height and grid cap \(O(q^2)\) at side length \(q\).

## Area formula and lower-cutoff exceptions

**PROVED ON PAPER.** Let \(u=\min(2d,K)\), \(D=h-\ell\). On \(0<a<u\), set \(s=a/2\). The upper section lies between \(H_\ell=h-Da/(2K-a)\) and \(\min(h,L-a)\). On \(d\le a<u\) its width is \((a-2d)(a-K)/(2K-a)>0\). Integrating and applying the physical Jacobian \(1/4\) gives the supremum

\[
 Z_\ell=\tfrac14\left\{D\left[2K\log\frac{2K}{2K-u}-u\right]
                          -\tfrac12(u-d)^2\right\}.
\]

Here \(\eta<\ell\) so the lower cutoff does not truncate any of these sections. For \(c=5/4,h=1/3\), \(d=1/6,\ell=1/12,K=5/12,u=1/3\), giving the formula in the opening paragraph.

**PROVED ON PAPER.** If \(\eta\ge\ell>0\), the two-step lower-old point \(W\) is no longer available. Indeed at \(\eta\ge h/2\) there are no odd returns at all. For this fixed strip, zero-tag points with \(a\) bounded away from zero can all be added using the convex rank \(\exp(Ta)\) at large fixed \(T\), since every zero return has \(A<a/2\). Nevertheless the *total tile area* for any positive \(\eta\) does not exceed the untrimmed five-polygon base area plus \(Z_{\max(\ell,0)}\).

To prove this bound at every \(\eta\), start from \(U\) and use only near-upper-right odd returns of tag 10. For a starting point \((A,m)\), limits at level \(m/2\) range in abscissa from \(A/2\) to \((L+A)/2\). For the interior of this interval the formulas for \(p_x,p_y\) give \(p_x>1/2,\ p_y<1/2\), and the level tends to \(c\) from below. Both endpoints are obtained as limits. After \(j\) steps, at level \(h_j=h/2^j>\eta\) the limiting abscissas fill
\[
            [s/2^j,\ L-(L-s)/2^j].
\]
This follows by induction from the preceding interval, which varies continuously with its predecessor. All finite paths may be perturbed into actual open rows since \(h_j>\eta\) and the old upper band extends to \(c\).

If \(n>2\eta\), choose \(j\) with \(n/2\le h_j<n\). When \(n<H_0(a)=h(L-a)/(L-s)\) the interval's right endpoint exceeds \(a\), and its left endpoint is below \(a\). The triangle formed by \(U\), the rightmost descendant, and the descendant at \((a,h_j)\) again contains \(q\) in its interior. Hence above \(2\eta\) every possible zero tag lies within the untrimmed \(\ell=0\) envelope. The uncertain base area between \(\eta\) and \(\min(2\eta,h)\) is at most \(M=L\eta-\eta^2/2\), the base area removed between zero and \(\eta\). The two odd sheets lose \(M/2\) in physical area, while the uncertain sheet contributes at most \(M/4\).

If \(\ell>0\) and \(\eta\ge\ell\), the extra step from \(Z_0\) to \(Z_\ell\) costs at most
\[
 Z_0-Z_\ell\le\frac{\ell}{4}\int_0^L\frac{a}{2L-a}\,da
     =\frac{\ell L}{4}(2\log 2-1)<\frac{\ell L}{8}.
\]
Indeed the difference of the upper allowances \(ha/(2L-a)\) and \((h-\ell)a/[2(L-\ell)-a]\) on \(0<a<\min(2d,L)\) is exactly \(\ell\,a/(2L-a)\) times \((2d-a)/(2(L-\ell)-a)\in[0,1]\). Taking nonnegative parts only decreases the difference. The residual odd-sheet loss \(M/4\ge\eta L/8\) pays this cost. If \(\ell\le0\) only the \(Z_0\) bound is required. A matching limiting lower bound when \(\ell\le0\) follows from the same perspective proof with shift zero and \(\eta\downarrow0\): there are no lower-old odd returns, and all the inequalities used in the lower construction still apply.

**COMPUTED.** With the fixed trims \(\epsilon=10^{-6},\eta=1/60000\) and \(c=5/4,h=1/3\), the limiting whole-tile coefficient is between \(2.65804371512442939308\) and \(2.65804371512442939313\). Taking both positive trims to zero in a sequence of fixed constructions makes the five-polygon base area tend to \(7/24\). The resulting limiting coefficient lies between \(2.65802617484457580137\) and \(2.65802617484457580142\). For each desired asymptotic slack one chooses a single finite rank and positive trims before applying the integer transfer. [Rational arithmetic referee](../work/phase14_convex_return_ceiling.py)

    python work/phase14_convex_return_ceiling.py
