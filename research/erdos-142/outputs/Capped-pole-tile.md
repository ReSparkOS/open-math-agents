# A capped denominator improves the paired-slant tile

**COMPUTED.** At positive trim \(10^{-9}\) the physical area is enclosed by
\[
0.296270701649\ \leq\ \theta\ \leq\ 0.296270701700 .
\]
An independent rational Riemann enclosure contains this interval. The [exact checker](../work/phase23_clipped_pole.py) runs both calculations and checks the modular rows on the actual rational cut, including both branches of the new denominator. The cap exponent on a fixed two-dimensional mesh is 2.

**LEAN-CHECKED.** The [generic clipping lemma](CappedPerspectiveRank.lean) proves preservation of the upper mixed-row score, the midpoint inequality for the clipped rank, and its identity with the displayed perspective at every positive integer power. The full numerical tile and area above are checked by the separate real-arithmetic and rational-integral verifier.

### Construction

**PROVED ON PAPER, with the physical cases checked by exact real arithmetic.** Take \(d=13/42,\ L=8/13,\ \xi=1/98,\ r=11/117,\ x=1/384,\ \epsilon=10^{-9}\). The parameters of the paired-slant construction are
\[
h=L-d,\quad D=1/2-h,\quad T=1/4-d/2,\quad
v=\min((d-T)/2,D/2),\quad H=h+v,\quad K=(H-D)/2 .
\]
Set \(A=3/4-d/2,\ B=A+1/2,\ c=(3-L)/2,\ C_0=L-\xi,\ C=C_0+\epsilon,\ M=C_0-1/2\). Put
\[
\mu=M/(2M+r)^2,\qquad \lambda=(M+r)/(2M+r)-\mu r,\qquad
\tau(s)=\xi(\lambda+2\mu(c-s)),\quad \beta=T+\tau(B),\quad g=1-2\mu\xi .
\]
Keep the three old polygons from the paired slant: in the open unit square with sum \(s<c\), keep \(X>1/2,\ A<s<B\), or \(X>1/2,\ Y<1/2-\tau(s),\ s>B+\epsilon\), or \(X<1/2,\ Y>1/2,\ s>B+\epsilon,\ s+X>3/2+\epsilon-\tau(s)\). They retain the old squared-sum and folded-coordinate height.

For the new sheets use coordinates \(0<a<1/2,\ b=L-a-n>0,\ \epsilon<n<R(a)\), where
\[
R(a)=\min(H,L-a,h+\max(0,(a-\beta)/g)).
\]
The physical tag \(ij\) is \(((1-a+i)/2,(1-b+j)/2)\).
Write \(\phi_0(a)=C_0-\max(a,x)\), \(\phi(a)=\phi_0(a)+\epsilon\), and \(z=D+2n\). Keep the odd tags 10 and 01 if \(n>K\), or \(n\phi_0(0)<z\phi_0(a)\), or both \(z>h\) and \(n\phi_0(\beta+g(z-h))<z\phi_0(a)\). On the same set keep the zero tag when
\[
 (1+\epsilon)R(a/2)\phi(a)<n\phi(a/2).
\]
The new height uses \(J=\phi(a)(n/\phi(a))^k,\ k=20\,000\,000\,000\).

### Why clipping works

On an upper odd return the old physical row bounds give \(n_e>2n_m\) and \(n_e(C_0-a_m)\ge n_m(C_0-a_e)\). If \(a_m\ge x\), clipping can only reduce the endpoint denominator. If \(a_m<x\), the middle denominator is globally maximal. Thus \(n_e\phi_0(a_m)\ge n_m\phi_0(a_e)\) in both cases. On a lower return, \(n_e>D+2n_m\) and \(n_m<K\). Its endpoint abscissa is nonnegative and, if \(D+2n_m>h\), exceeds \(\beta+g(D+2n_m-h)\). The revised lower-corner guard gives the same inequality.

Adding \(\epsilon\) to every denominator converts this weak inequality into \(n_e\phi(a_m)\ge(1+\epsilon)n_m\phi(a_e)\). This follows from \(n_e>2n_m\) and \(\phi(a_e)\le1\). On a zero return \(2a_m<a_e\). Compare the middle rate with \(R(a_e/2)/\phi(a_e/2)\). For the descending roof face, if \(a_m\ge x\) the function \((L-a)/(C-a)\) is increasing, so \(n_m/\phi(a_m)\le (L-a_e/2)/\phi(a_e/2)\). If \(a_m<x\), \(n_m<h\) because \(x<\beta\), and \(R(a_e/2)\ge h\) throughout \(a_e/2\le1/4\); also \(\phi(a_m)\ge\phi(a_e/2)\). The two constant roof faces and the increasing roof face follow from monotonicity directly. This proves the positive score margin required by the zero-endpoint rule.

Midpoint convexity survives clipping. Since \(k\ge1\), \(J\) is the maximum of the two convex perspectives with denominators \(C-x\) and \(C-a\). On mixed rows the power margin gives \(J_e>(5/2)J_m\) by Bernoulli's inequality and \((1+k\epsilon)(C-1/2)/(C-x)>5/2\). The bounded height assembly adds the ordinary quadratic energy on the new domain and a sufficiently large multiple of \(J\). Each fixed positive trim gives a positive lower rank and finite upper rank throughout. The physical old–old, new–new and mixed reductions are all among the exact verification queries.

### Where the extra area comes from

The lower-branch endpoint with the largest denominator can have \(a_e\) near zero. Reducing its denominator by \(x\) restores odd-sheet width \(xn/(D+2n)\) wherever the original lower-corner constraint binds away from the transition. On an interval of positive length this gives area of order \(x\).

Only \(0<a<2x\) can change the zero threshold. Here the roof is identically \(h\), and at zero positive-score slack the lost doubled-base zero area is exactly
\[
h\left(2C\log\frac C{C-x}-2x-\frac{x^2}{2(C-x)}\right)=O(x^2).
\]
Thus sufficiently small clipping strictly improves the single-pole score whenever the original flat-donor lower corner is active on a positive-length interval. The additional area belongs to the odd sheets. In particular, taking the maximum of the two perspectives does not enlarge the zero sheet here. This comparison is local to the paired-slant family and does not establish the order asked for in Erdős 142.
