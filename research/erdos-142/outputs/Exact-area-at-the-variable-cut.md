# Exact limiting area at the variable cut

**PROVED ON PAPER.** At \((d,L,v)=(17/56,49/80,107/1120)\), the limiting area of the [specified three-tag construction](Variable-cut-family-and-area.md) is
\[
\theta=\frac{1120279}{5017600}
+\frac{749}{51200}\log\frac{5363}{5243}
+\frac{1211}{12800}\log\frac{343}{288}
+\frac{3227}{12800}\log\frac{576}{469}
+\frac{3171}{25600}\log\frac{469}{453}.
\]
Here the logarithms are natural. This is the area as the trims and score tolerance tend to zero. A finite positive-trim witness has its own area.

**COMPUTED with rational bounds.** The adjacent decimals below enclose the exact area and its corresponding coefficient.

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| \(\theta\) | 0.296245034269775500140930560397307420655 | 0.296245034269775500140930560397307420656 |
| \(2\sqrt{\log_2(1/\theta)}\) | 2.64963176571661403109431761656199715 | 2.64963176571661403109431761656199716 |

The earlier projection 0.29624503426977 agrees by truncation, with difference less than \(5.51\cdot10^{-15}\). [Standard-library verifier](../work/phase23_variable_limit_integral.py) · [Exact output](../work/phase23_variable_limit_integral.log)

## Integrating each sheet vertically

**PROVED ON PAPER.** Use \((h,T,D,H,K)=(173/560,11/112,107/560,453/1120,239/2240)\), \(u=L-H\), and \(e=L-1/2\). Before the low-corner trim, the common vertical roof \(U(a)\) has successive formulas \(h,\ h+a-T,\ H,\ L-a\) with breaks \(T,T+v,u\). Thus \(I(x)=\int_0^xU(a)\,da\) is elementary.

The corner lies below \(K<e\). At those levels the full horizontal range is \(0<a<1/2\). Below \(n_0=(h-D)/2=33/560\), the excluded width is the positive part of \(Ln/(D+2n)-e\), activated at \(n_1=eD/(1-L)=963/17360\). Between \(n_0\) and \(K\), the excluded width has positive denominator and numerator \(-2n^2+(L-T-D+h-2e)n-eD\); its negative discriminant excludes any further loss. The area lost per unscaled odd sheet is therefore
\[
 Q=(L/2-e)(n_0-n_1)-\frac{LD}{4}\log\frac{D+2n_0}{D+2n_1}.
\]

The zero lower boundary is \(R(a)w(a)\), with \(w(a)=(L-a)/(L-a/2)\) decreasing and \(R(a)=\min(H,\max(h,h+a/2-T))\). It lies above \(K\): for \(a\le2/5\) use \(h w(2/5)>K\), and for \(a\ge2/5\) use \(H w(1/2)>K\). The zero sheet consequently loses nothing to the low-corner trim. Up to \(a=u\), the roof dominates \(R(a)\) and \(w(a)<1\) for \(a>0\). Beyond \(u\), positive width amounts to \(R(a)<L-a/2\), which holds up to \(2u\) since \(T+v<u\). Above \(2u\), \(R(a)=H\) and the zero width vanishes.

The total new area is therefore
\[
 \frac14\left[2I(1/2)-2Q+I(2u)-\int_0^{2u}R(a)w(a)\,da\right].
\]
On each of the three intervals with breaks \(2T,2(T+v)\), write \(R(a)=r+sa\). A primitive of \((r+sa)w(a)\) is \(2(r+sL)a+sa^2+2L(r+2sL)\log(L-a/2)\). Adding the old area \((1/4-(A-1/2)^2)/2+(c-1)/2\) gives the stated rational constant and four logarithms. The verifier uses the positive series for \(2\operatorname{atanh}((x-1)/(x+1))\) with a geometric remainder and integer square-root bracketing.
