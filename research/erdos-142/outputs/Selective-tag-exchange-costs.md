# Area costs of deleting just one odd tag

**PROVED ON PAPER.** Fix the variable cut \(L=49/80,\ D=107/560,\ h=173/560,\ H=453/1120\). This note concerns the limiting mixed-row score \(f(a,n)=n/(L-a)\) on its doubled base. Assume only that every retained mixed row with old partner satisfies \(f(e)\ge f(m)\) for its new endpoint and middle. This is a condition on this score. The argument gives no obstruction to a different height assigning a different order. All areas below are doubled-base areas; actual areas of individual tags are one quarter as large.

The physical representative of tag \(ij\) at base \((a,n)\) is \(((1-a+i)/2,(1-b+j)/2)\), with \(b=L-a-n\). Doubling the middle erases both tags modulo one. Thus a bad mixed row forbids every tag at that middle, although it may involve just one tag at the endpoint.

### Refilling the missing lower corner

Write \(t_0=963/17360,\ t=33/560,\ z=D+2n\). Relative to the full odd outline, the original limiting low guard excludes precisely the corner
\[
M=\{t_0<n<t,\ L-Ln/(D+2n)<a<1/2\}
\]
up to null lines. This follows by the square completions in [the corner verifier](../work/phase22_variable_linear_corner.py). If any measurable part \(E\) of \(M\) is refilled with one or more tags, the original tag 10 must lose at least \((346/33)|E|\) area.

Indeed, set \(u=L-z(L-a)/n\). Throughout \(M\) one has \(0<u<1/44,\ 749/2480<z<h\), since \(u\) increases in \(a,n\). For any compact subset of \(E\), take a sufficiently small constant \(\sigma>0\), and place a tag-10 endpoint at
\[
N=z+\sigma,\qquad A=L-(z+2\sigma)(L-a)/n .
\]
This lies in the original odd sheet: \(0<A<1/44,\ 749/2480<N<h\), well above the low-corner guard. Its score is \((z+\sigma)n/((z+2\sigma)(L-a))<f(a,n)\). Its physical old partner has coordinates \(1-a+A/2,\ 1/2-b+(L-A-N)/2\). The first lies in \((1/2,1)\), and the second in \((0,1)\), as follows directly from \(343/692<a<1/2,\ t_0<n<t,\ 0<A<1/44,\ 749/2480<N<h\). Its level is \(c+n-N/2=B-\sigma/2\), strictly within the old lower polygon. Thus the tag-10 endpoint must be deleted. Its counterpart with tag 01 cannot be an old lower partner on this corner since the reflected first coordinate is \(1/2-a+A/2<1/2\).

The displayed map is injective, with Jacobian \(2(z+2\sigma)/n>2h/t=346/33\). The area formula for this smooth injection gives the bound, then inner regularity exhausts measurable \(E\). Even putting all three tags at each refilled point earns at most \(3|E|\).

### Adding zero sites below the score envelope

Put \(R(x)=\min(H,\max(h,h+x-11/112),L-x)\). For any new zero endpoints on a measurable set \(E\) inside the original outline with
\[
  0<n<R(a/2)\frac{L-a}{L-a/2},
\]
both original odd tags must lose at least the following total area:
\[
 \int_E\frac{L-a/2}{L-a}\,da\,dn.
\]
For positive-area \(E\) this exceeds the entire zero gain \(|E|\).

On a compact part of \(E\) use the middle \(x=a/2-\sigma,\ m=n(L-a/2)/(L-a)+2\sigma\). Its projection lies strictly within the original odd domain for small positive \(\sigma\): \(x<1/4,\ m<R(x)\), and the original low guard does not clip any \(x<1/4\). Its score exceeds the endpoint score since \(2>n/(L-a)\). With the tag-00 endpoint the old partner has first coordinate \(1/2-x+a/2=1/2+\sigma\) and second coordinate \(1/2-(L-x-m)+(L-a-n)/2\). Its level is \(1-L/2+m-n/2\). At \(\sigma=0\) this exceeds \(1-L/2>67/112\) and is strictly below \(1-L/2+H=123/112\). Both coordinates lie in \((0,1)\) as follows from this level and the first coordinate tending to \(1/2\). The middle, regardless of tag, must therefore be absent. Its injective map has Jacobian \((L-a/2)/(2(L-a))\), independent of \(\sigma\). Pay one copy per old odd tag and exhaust \(E\) by compact subsets.

The two estimates charge different changes. Their deletion regions may overlap, so they do not add to a bound on simultaneous repairs. If the two odd supports together continue to cover the full original odd footprint, the second estimate rules out any extra zero sites of positive area beneath the envelope.

**COMPUTED.** The [symbolic checker](../work/phase23_selective_tag_exchange.py) verifies the physical row equations for all three middle tags, the score inequalities and the numerical domains of both maps. All eleven counterexample queries are unsatisfiable.
