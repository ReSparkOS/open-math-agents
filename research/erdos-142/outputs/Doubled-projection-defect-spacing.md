# Defect spacing in the doubled projection

**PROVED ON PAPER.** Let \(S\) be an open admissible subset of the unit \(d\)-torus. Write \(B=2S\) and \(D=\sup h-\inf h<\infty\), where \(h\) has the EHPS squared-chord gain. Repeated-endpoint inequalities in both directions tie all occupied lifts over \(w\in B\); denote their common height by \(H(w)\). Haar measure is normalized to one.

Fix \(v\ne0\) on the base torus, and put \(c=\operatorname{dist}(v,\mathbb Z^d)^2\), using any representative. The exact set of centers with a midpoint row in this direction is
\[
G_v(S)=B\ \cap\big(v+2(S\cap(S-v))\big).
\]
Indeed, the endpoints are \(p,p+v\), their doubles are \(w-v,w+v\), and their sum is \(w=2p+v\). Any occupied lift over \(w\) is a middle. Their ordinary representative distance is at least \(\sqrt c\). Consequently
\[
H(w-v)+H(w+v)-2H(w)\ge c\qquad(w\in G_v(S)).
\]
Each center may use different lifts.

**PROVED ON PAPER.** If \(n\) consecutive centers in direction \(v\) belong to \(G_v(S)\), then
\[
D\ \ge\ \frac c2\left\lfloor\frac{(n+1)^2}{4}\right\rfloor .
\]
For the \(n+2\) height samples \(y_0,\ldots,y_{n+1}\), the sequence \(y_j-cj^2/2\) is convex. Interpolating its two endpoints bounds \(y_j\) above by their original linear interpolation minus \(cj(n+1-j)/2\). Maximize the latter gap over integer \(j\). If \(N\) is the smallest positive integer at which the displayed right side exceeds \(D\), at least one center fails on every length-\(N\) run. Translation invariance gives
\[
1-|G_v(S)|\ge 1/N.
\]
The spacing constant is sharp given just the scalar second-difference inequalities. On a period of length \(N\), repeat \(y_j=-cj(N-j)/2\) for \(0\le j<N\). All but one site have second difference \(c\), and the oscillation is exactly \(c\lfloor N^2/4\rfloor/2\).

**PROVED ON PAPER.** Choose \(a\) with \(2a=v\). A point \(p\in S\) with \(p-a,p+a\in S\) certifies \(2p\in G_v(S)\). Thus \(B\setminus G_v(S)\) is contained in the double of \((S\setminus(S-a))\cup(S\setminus(S+a))\). Doubling multiplies measure by at most \(2^d\), giving
\[
1-|B|+2^d |S\mathbin{\triangle}(S+a)|\ \ge\ 1/N.
\]
When \(|B|=1\) and \(D>0\), take \(v=t e\bmod1,\ a=te/2\) for a unit direction \(e\), then \(N|t|\to\sqrt{8D}\). In particular
\[
\liminf_{h\to0}\frac{|S\mathbin{\triangle}(S+he)|}{|h|}
\ \ge\ \frac{2^{1-d}}{\sqrt{8D}} .
\]
For a finite-perimeter set the left side is its directional variation. This is a lower bound on boundary variation even when the area of the projected holes is zero.

There is a deletion test for a proposed footprint \(T\supseteq S\). Form \(G_v(T)\) by the same restricted sum formula and set \(R=\bigcap_{j=0}^{N-1}(G_v(T)-jv)\). Each run in \(R\) loses at least one of its witnesses, hence some base among the \(N+2\) sites \(w-v,\ldots,w+Nv\) must be the double of a point in \(T\setminus S\). Consequently \(|T\setminus S|\ge |R|/[2^d(N+2)]\). This test requires a prescribed cap \(D\).

**PROVED ON PAPER.** Locally, openness supplies a common inverse branch of doubling in \(S\), so \(H(w)-\|w\|^2/2\) is midpoint convex in a small lifted ball. Boundedness makes it convex there; restricting to lines gives convexity on any convex subset of the lifted projection. This bounds the length of a straight segment there by \(\sqrt{8D}\) and excludes complete rational geodesics. Projection measure nevertheless can equal one. The open half-cube \(S=(0,1/2)^d\), with \(h(p)=2\|p-(1/4,\ldots,1/4)\|^2\), has \(B=(0,1)^d\bmod1\). Every physical midpoint equation inside the half-cube is an ordinary one, with the required squared gain.

**COMPUTED.** A six-site subset of \(\mathbb Z/22\) realizes a sharp three-center run with respective witness tags \(0,0,1\) and height oscillation \(2/121\). The checker verifies all 16 ordered midpoint rows with the ordinary squared chord, the exact good-center set, and the sharp scalar sequences through period 100. [Exact checker](../work/phase16_projection_defects.py) · [Output](../work/phase16_projection_defects.log)
