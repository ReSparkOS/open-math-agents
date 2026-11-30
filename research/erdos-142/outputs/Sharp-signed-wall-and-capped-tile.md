# A sharper old wall and two extremal mixed rows

**COMPUTED.** The best positive-trim tile checked here has \(0.296278504963\le\theta\le0.296278505014\). Its coefficient \(2\sqrt{\log_2(1/\theta)}\) lies between **2.649508733498 and 2.649508733687**. The cap exponent is 2. These are continuum bounds from exact computation. The generic clipped-rank lemma has been formalized in Lean.

| Wall and cap | Certified lower area | Certified upper coefficient |
|---|---:|---:|
| Three earlier increasing tangents, one signed tangent, \(x=1/384\) | 0.296276760222 | 2.649515146827 |
| The same three increasing tangents, four signed tangents, \(x=1/374\) | 0.296276783756 | 2.649515060323 |
| Three sharper increasing tangents, four signed tangents, \(x=1/374\) | 0.296277939080 | 2.649510813699 |
| Nine sharper increasing tangents, five signed tangents, \(x=1/374\) | 0.296278504963 | 2.649508733687 |

Use \(d=13/42,\ L=8/13,\ \xi=1/98,\ \epsilon=10^{-9}\) and the conventions of the [three-support tile](Three-support-capped-tile.md). The upper old level cutoff remains \(B+\epsilon\). The upper-left slanted inequality is \(X+s>3/2+2\epsilon-\tau(s)\). The combined upper width is \(1/2-2\epsilon\) throughout \(B+\epsilon<s<c\); all four calculations include this change. For the four-wall case the largest magnitude of \((s+\tau(s))'\) is \(442200000/236536783<2\). Every wall slope in the doubled base is positive.

### The sharp mixed-row wall

**PROVED ON PAPER.** Write \(\ell=L-1/2,\ M=\ell-\xi,\ r=n_e-2n_m\). For \(0<r<D\) let \(u(r)\) be the smaller root of
\[
 -2u^2+(r+2\ell+\xi)u-\xi(r+\ell)=0,\qquad
 v(r)=(\xi+r)/2-rM/(H-r).
\]
The displacement \(w(r)=\min(u(r),v(r))\) suffices for the limiting upper mixed-row comparison with pole \(C_0=L-\xi\). Both curves have physically attainable contacts on the fixed outline described below. The input \(r\) equals \(2(c-s)\), where \(s\) is the old partner's sum.

Set \(n=n_m,\ b=b_m,\ S=2b_m-b_e\). The desired score difference is \(r(b-\xi)+n(S-\xi)\). The physical box gives \(b\ge S/2,\ b+n\ge\ell,\ 2n+r\le H\). If \(S\ge2u\), use \(b\ge\max(u,\ell-n)\). The lower bound decreases up to \(n=\ell-u\) and increases afterward, with slopes \(2u-\xi-r\le0\) and \(2u-\xi\ge0\). At the junction the quadratic makes it zero. If \(S\ge2v\), use \(b\ge\ell-n\) to obtain \(rM+n(2v-\xi-r)\ge0\) directly.

The first curve is strictly below the previously sufficient \(\xi(M+r)/(2M+r)\) for \(r>0\). Its worst case has \(n=\ell-u\). Replacing this by \(M\) leaves slack \((\xi-u)(2u-\xi)\) at the former rational wall. The sharp root satisfies \(u(0)=\xi/2,\ \xi/2<u(r)<\xi\). Writing \(P=r+2\ell+\xi-4u\), implicit differentiation gives \(0<u'=(\xi-u)/P<1/2\) and \(u''=(4(u')^2-2u')/P<0\). The signed curve \(v\) is also concave. Rational contacts on \(u\) result from choosing rational \(u/\xi\) and solving its equation for \(r\); the slopes are then rational. The minimum of upper tangents to these two curves suffices for the upper score.

### Physical necessity and scope

**PROVED ON PAPER.** Fix this limiting score and keep the tag-10 sheet of the certified seven-support outline. Consider reducing the old upper-right displacement at any level \(s=c-r/2,\ 0<r<D-2\epsilon\), with all old points \(Y<1/2-\tau(s),\ X>1/2\) occupied at that level inside the unit square. A value \(\tau(s)<w(r)\) allows a mixed row with \(n_e/(C_0-a_e)<n_m/(C_0-a_m)\). The claim holds for the capped denominator too: both abscissae stay above \(1/374\).

If \(u<v\), choose \(w'\) slightly below \(u\) and above \(\tau(s)\). Start from \(a_m=1/2,\ b_m=w',\ b_e=0,\ n_m=\ell-w',\ n_e=2n_m+r\). The score difference is the quadratic evaluated at \(w'\), which is negative. Set \(a_m=1/2-\delta,\ b_e=\delta,\ b_m=w'+\delta/2\) and recalculate the levels with \(n_e-2n_m=r\). The perturbed sites are interior for small positive \(\delta\) because \(u<v\) is equivalent to \(2(\ell-u)+r<H\).

If \(v\le u\), choose \(w'\) slightly below \(v\) and above \(\tau(s)\). Start with \(a_m=1/2,\ n_e=H,\ n_m=(H-r)/2,\ b_m=\ell-n_m,\ b_e=2(b_m-w')\). The difference vanishes at \(w'=v\) and decreasing \(w'\) makes it negative. Set \(a_m=1/2-\delta,\ n_e=H-\delta\) and update the other variables by the same equations. Both families use the reflected old partner
\[
 (1-a_m+a_e/2,\ 1/2-b_m+b_e/2).
\]
It has sum \(s\), first coordinate strictly above \(1/2\), and second coordinate \(1/2-w'<1/2-\tau(s)\). Both new levels exceed the lower-corner cutoff \(K\). On the signed-contact branch \(a_e\) at equality is at least \(14467/72618\), strictly above the seven-support top plateau's starting abscissa \(87725567/444312596\). The [ten exact witness checks](../work/phase23_sharp_wall_witnesses.py) verify the contact bounds and residuals for every \(0<r<D\). Other ranks or changes to the retained odd supports are outside this necessity statement.

### Reproduction

**COMPUTED.** The [full verifier](../work/phase23_signed_wall_capped.py) checks 211 physical and baseline counterexample systems, five capped-score systems, the old width on every affine cell and the area integral with outward rational logarithm bounds. The capped denominator \(C-\max(a,x)\) is at least \(C-1/2>0\), where \(C=C_0+\epsilon\). On upper returns with \(a_m\ge x\) clipping decreases only the endpoint side of the comparison. If \(a_m<x\) the middle denominator is maximal. The \(k=20\,000\,000\,000\) power pays a mixed rank factor greater than \(5/2\). The underlying [maximum-of-perspectives lemma](CappedPerspectiveRank.lean) is **LEAN-CHECKED**. To reproduce the last row run

~~~
python work/phase23_signed_wall_capped.py --implicit 51/100 27/50 57/100 3/5 63/100 33/50 69/100 18/25 73/100 --top 187/1000 189/1000 191/1000 193/1000 97/500 --cap 1/374
~~~
