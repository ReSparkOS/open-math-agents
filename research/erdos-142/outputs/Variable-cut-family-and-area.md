# A shoulder of variable height, with a curved lower corner

**PROVED ON PAPER (area formula).** In the unit square let \(s=x+y\). Put \(A=3/4-d/2,\ B=A+1/2,\ c=(3-L)/2,\ h=L-d,\ T=B-1,\ D=1/2-h,\ H=h+v,\ K=(H-D)/2\). The three old polygons have \(0<x,y<1,\ s<c\) and respectively

- \(x>1/2,\ A<s<B\),
- \(x>1/2,\ y<1/2,\ B+\varepsilon<s\),
- \(x<1/2,\ y>1/2,\ B+\varepsilon<s,\ s+x>3/2+\varepsilon\).

Use \(a,b>0,\ a<1/2,\ n=L-a-b\). The tag \((i,j)\) denotes the physical point \(((1-a+i)/2,(1-b+j)/2)\). Both one-bit tags 10 and 01 occupy the same region \(S\). Its inequalities at zero trim are \(0<n<H,\ n<\max(h,h+a-T)\), together with the following lower-corner restriction if \(n<K\). Set \(z=D+2n\) and \(E=0\) for \(z<h\), \(E=\max(0,T+z-h)\) for \(z\ge h\). Require \(n(L-E)<(L-a)z\). Boundary curves have zero area.

Tag 00 occupies \(Z\subseteq S\) wherever
\[
  n(L-a/2)>(L-a)R(a),\qquad
  R(a)=\min\{H,\max(h,h+a/2-T)\}.
\]
Tag 11 is absent. For actual positive trims replace \(0<n\) by \(\eta<n\), set \(C=L+u\), and require \(n(C-a/2)>(1+t)(C-a)R(a)\) on tag 00, with \(u,t>0,\ tC\le u\). The main term of the new height is \((C-a)(n/(C-a))^k\) with \(k\) chosen after fixing \(u,t\). Old and new offsets and a quadratic correction are as in the [previous construction](Thirds-cut-rational-witness.md).

**PROVED ON PAPER.** The exact limiting area in the neighborhood of the specified point is the following definite integral. This follows by changing variables to \((a,n)\), whose tag map has determinant \(1/4\).
\[
 \theta(d,L,v)=\frac{1/4-(A-1/2)^2}{2}+\frac{c-1}{2}
       +\frac14\int_0^H\int_0^{1/2}
                          \bigl(2\,1_S(a,n)+1_Z(a,n)\bigr)\,da\,dn.
\]
Here \(b=L-a-n\) in the integrand. The exact old term is for \(0< B-1<c-1\) and the three polygons in this neighborhood. The formula is obtainable as a limit from strictly positive trims by dominated convergence. The conditions checked for old/new separation and mixed and all-new rows are \(1/6\le d\le1/2,\ L\ge1/2,\ 0\le2v\le d-T,\ h+2v\le1/2\). The separate old-height and integer certificates depend on the point.

**COMPUTED.** Fix \(d=17/56,\ L=49/80,\ v=107/1120\). Then
\[
 (A,B,c)=(67/112,123/112,191/160),\quad
 (h,T,D,H,K)=(173/560,11/112,107/560,453/1120,239/2240).
\]
Direct quadrature gives \(\theta\simeq0.29624503427\) and a limiting coefficient about \(2.64963177\). The rational inner-section calculation gives a smaller area exceeding \(0.29624026\). It checks an integral for the limiting set. A fixed, positively trimmed polygon plus its height is required to certify an improved integer coefficient in Lean. The verified predecessor is \(2.649759\). [Exact geometry and rational quadrature](../work/phase22_beyond_half_referee.py) · [Thirds integer theorem](ThirdsCutHeadline.lean)

