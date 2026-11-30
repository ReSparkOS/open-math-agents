# The largest permitted shoulder width maximizes the certified area

**PROVED ON PAPER.** Keep the old cut parameters \(d,L\) fixed. Write \(h=L-d\), \(T=1/4-d/2\), \(D=1/2-h\), \(H=h+v\) and \(K=(H-D)/2\). Use the exact limiting sets in [the variable-cut construction](Variable-cut-family-and-area.md), including the lower guard on every tag and the variable lower boundary on tag 00. Suppose \(D>0\), \(0<T\), \(0<d<1/2\), \(h>0\), \(v\ge 0\) and \(2v\le d-T\). Throughout any interval of permitted widths in this range, with \(W=d-T-2v\), the physical area satisfies
\[
 \frac{d\theta}{dv}\ \ge\ \frac{W}{16}
\]
at almost every width. In particular reducing \(v\) cannot improve the area at \(d=17/56,L=49/80,v=107/1120\). This is a result about the family with the stated score and guard.

**Top gain.** The newly admitted horizontal section at \(n=H\) has \(T+v<a<d-v\), of width \(W\). The physical upper bound \(a<1/2\) does not interfere because \(d<1/2\). All three tags occur there: the zero-score threshold at this height is at most \(H(L-a)/(L-a/2)<H\), and \(K<H\). The gain in physical area per unit width is \(3W/4\).

**Zero-score loss.** Only \(a>2(T+v)\) can be affected by raising the cap in \(R(a)=\min(H,\max(h,h+a/2-T))\). The part of the lower boundary depending on \(H\) is \(H(L-a)/(L-a/2)\). It can intersect the physical section \(n<L-a\) only for \(a<2(d-v)\), since \(H=h+v=L-d+v\). Its speed is at most one. The loss per unit width is at most \([2(d-v)-2(T+v)]/4=W/2\).

**Lower-guard loss.** If \(K>0\), advancing the cutoff \(n=K\) can remove an interval at that level. The unrestricted upper endpoint in \(a\) is at most \(L-K\). The retained guard extends to at least \(L-K(L-T-v)/H\), before the common cap \(a<1/2\) and lower bounds on \(a\) are applied. Indeed \(D+2K=H\), so the endpoint of any potentially dangerous return above the shoulder has \(a_e>T+v\) at the limiting section. For \(v>0\) this applies in an open neighborhood of the moving section; the single equality values at the cut have zero area. The removed width is at most \(KW/H\). The cutoff speed is \(1/2\). Even charging all three tags, the drift costs at most \(3KW/(8H)\le 3W/16\). If \(K<0\), it costs zero.

The other boundaries stay fixed. The exact region indicators are bounded by one and all moving thresholds are piecewise Lipschitz on the stated compact interior ranges, with positive denominators. Integrating the moving sections therefore yields the three derivative estimates and absolute continuity in \(v\). Their sum proves the bound. At the selected rational point the earlier row hypotheses restrict \(v\) to the interval ending at \(D/2=107/1120\). Dropping that row hypothesis and evaluating the area alone can produce a larger number.

## Trying a shoulder beyond the mixed-row bound

**PROVED ON PAPER.** At \(d=17/56,L=49/80\), start with the limiting reference set. Denote \(v_0=107/1120\), \(v_1=(d-T)/2=23/224\), \(H_0=h+v_0=453/1120\). Allow arbitrary insertions in the additional high shoulder at any \(v\le v_1\), and arbitrary deletions in the reference set. Keep the original mixed-return requirement that a new endpoint have greater rank than a new middle for a mixed row. Use the root \(F=n/(C-a)\) with any \(C\ge L\), or the power rank \(J=(C-a)F^k\) with integer \(k\ge1\). Each unit of physical area added on up to three high tags forces deletion of at least \(47/12\) units of physical area. If all four tags are allowed, the corresponding lower bound is \(47/16\). The claim compares the added cap with deletions; it does not price unrelated insertions in other regions.

Take any retained high middle \(m\) at level \(n_m=H_0+s\), where \(0<s<1/140\). Its abscissa satisfies
\[
 31/160<a_m<233/1120,
\]
since \(a_m>T+n_m-h\) and \(a_m<L-n_m\). The available width is at most \(1/70\). Consider the entire open rectangle of tag-01 endpoints
\[
 233/560<a_e<1/2,\qquad 0<n_e<2s.
\]
Its width is \(47/560\). These endpoints belong to the reference tile: \(b_e=L-a_e-n_e>0\), \(n_e<h\), and already the simple lower guard holds because \(2(1/140)L<(L-1/2)D\).

To each endpoint pair the old point
\[
 p=(1/2-a_m+a_e/2,\,-b_m+b_e/2).
\]
Its first coordinate is strictly greater than \(1/2\), since \(a_e>2a_m\). Its second lies in \((0,1)\), since \(b_m<1/70\) and \(b_e>L-1/2-1/70>2/70\). The sum \(p_1+p_2=A+s-n_e/2\) lies between the lower-old gates \(A=67/112\) and \(B=123/112\), below \(c=191/160\). Moreover \(p+\mathrm{lift}_{01}(e)=(1-a_m,1-b_m)\): all tags of the retained middle yield the same modular midpoint.

The root decreases strictly from the middle to this endpoint. Indeed
\[
 \frac{F_e}{F_m}
 \le \frac{2(1/140)}{H_0}\frac{L}{L-1/2}<1.
\]
Here \(C/(C-1/2)\) decreases for \(C\ge L\). Since \(J=nF^{k-1}\) and \(n_e<n_m\), the power rank also decreases. In the existing height \(G=U+VJ+\mathrm{energy}\), the old height is bounded above by \(M\), \(U=2M+3\), \(V\ge0\), and the new energy takes values in \([0,1]\). Thus retaining both partners even violates the plain nonnegative midpoint gain for that height.

For fixed \(m\), the pairing between physical endpoints and old points is a translation composed with a reflection and preserves area. The two original partner sets are disjoint. To meet every forbidden pair, the deleted area in their union must be at least the physical area of the endpoint rectangle, namely \(2s(47/560)/4\). This permits deleting whichever partner is cheaper at every pair.

Take \(s_*\) to be the supremum of retained excess levels. Applying the preceding bound at levels arbitrarily close to \(s_*\) forces deletion of at least \(2s_*(47/560)/4\). All three possible additions occupy at most \(3s_*(1/70)/4\), so the net loss is at least \(s_*/32\). With four additions, replace the factor 3 by 4. The result concerns the zero-trim geometric limit. [Exact arithmetic and modular-row verifier](../work/phase23_v_charge.py)
