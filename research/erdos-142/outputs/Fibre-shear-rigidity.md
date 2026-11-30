# The cost of moving full half-circle fibres

**PROVED ON PAPER.** Let \(I\) be an open horizontal interval in the unit square. Suppose the tile contains, at each \(x\in I\), the open vertical interval \((f(x),f(x)+1/2)\subset(0,1)\). One may omit finitely many full vertical lines, as explained below. Assume that on the tile there is a height \(H\) of finite oscillation \(B\) such that every modular midpoint row \(p+r=2q\pmod{\mathbb Z^2}\) satisfies
\[
 H(p)+H(r)-2H(q)\ \ge\ |p-r|^2 .
\]
The right side uses ordinary physical representatives in the unit square. Define the mean with normalized fibre length,
\[
 M(x)=2\int_0^{1/2} H(x,f(x)+s)\,ds.
\]
Vertical measurability follows already from the midpoint inequality and boundedness on each open interval. It also suffices to assume measurable height.

For \(x-h,x,x+h\in I\) we have the quantitative midpoint inequality
\[
 M(x-h)+M(x+h)-2M(x)\ ge\ 4h^2+[f(x+h)-f(x-h)]^2. \tag{1}
\]
Take the two endpoints at the same relative height \(s\). Their admissible middle has first coordinate \(x\); its offset in that fibre is
\[
 \left(s+\frac{f(x-h)+f(x+h)}2-f(x)\right)\bmod (1/2).
\]
One exceptional offset can hit a deleted boundary. This rotation preserves normalized length. Integrating the height inequality proves (1).

**Energy theorem.** The function \(M\) is convex and continuous on \(I\). The actual pointwise function \(f\) is locally absolutely continuous, belongs to \(W^{1,2}_{\rm loc}(I)\), and satisfies the measure inequality
\[
   4(1+|f'|^2)\,dx\ \le\ D^2M . \tag{2}
\]
Consequently, for an interior closed interval \(J\) at distance \(\delta>0\) from the ends of \(I\),
\[
 \int_J (1+|f'|^2)\,dx\le \frac{B}{2\delta}.
\]
This bounds the cost of a continuous transition as well. Moving the bottom by a net amount \(t\) across a subinterval of length \(w\) uses at least \(4t^2/w\) of the curvature measure there, in addition to the horizontal cost \(4w\). Each of two transitions into and out of a plateau pays its own cost.

To prove (2), bounded midpoint convexity implies ordinary convexity of \(M\). On a compact subinterval, local Lipschitz continuity of \(M\) and (1) imply \(|f(x+h)-f(x-h)|^2=O(h)\); this proves continuity of the specified representative of \(f\). With \(\mu=D^2 M\), convexity gives
\[
 \frac{M(x+h)+M(x-h)-2M(x)}{h^2}
  =\int \frac{(h-|x-y|)_+}{h^2}\,d\mu(y).
\]
The kernels have integral one. Integration of (1) gives a uniform local \(L^2\) bound on \((f(x+h)-f(x-h))/(2h)\). Any weakly convergent subsequence has distributional limit \(f'\), so \(f\in W^{1,2}_{\rm loc}\). Multiply by a nonnegative compactly supported smooth test function. Weak lower semicontinuity and the approximate identity give (2). The bounded range of \(M\) implies that its one-sided slopes on \(J\) lie between \(-B/\delta\) and \(B/\delta\) by comparison with secants extending to the ends of \(I\). Thus \(\mu(J)\le 2B/\delta\). Cauchy–Schwarz gives the transition cost.

**Missing seams.** The same conclusions extend across finitely many omitted vertical lines, with the continuous representative there. At a seam the bounded convex means on the two adjacent intervals have finite one-sided limits. Take an ordinary midpoint strictly to the left with one endpoint on each side, then let all three abscissae tend to the seam. Dropping the nonnegative cost in (1) orders the two limits. Taking the midpoint to the right reverses the order. The common value gives a continuous midpoint-convex extension by approximation. The pointwise modulus from (1) then extends \(f\) continuously across the seam. For each \(h\) the missing points affect a finite exceptional set in the integral proof.

**Exact finite certificate for a jump.** Take a uniform grid across a seam with abscissae \(x_j=\xi+(j+1/4)h\), \(-N\le j\le N\). It avoids the seam itself. Sum (1) at each interior point with weight \(N-|j|\). All internal means cancel, except the middle coefficient \(-2\); hence
\[
 2B\ \ge\ M(x_{-N})+M(x_N)-2M(x_0)
 \ \ge\ 4N^2h^2+N|f(x_1)-f(x_{-1})|^2.
\]
Here \(\xi\) is the seam and \(x_0=\xi+h/4\). For a vertical translation of the original thirds-cut fibres, choose \(Nh\) fixed inside the plateau edges and take \(N\to\infty\). At a jump of size \(|t|\), the last difference in absolute value is at least \(|t|-2h\), since the original bottom is \(3/5-x\). The right side diverges linearly. This excludes every nonzero plateau shift for an arbitrary bounded height, even when its seam lines are removed.

**Original height test.** More generally, set \(f(x)=A-x+u(x)\) with \(A=3/5\), \(B_0=A+1/2=11/10\). For the original sum-level height to have nonnegative total carry on these rows, \(u\) must be midpoint convex for the small shifts under consideration (for example \(\operatorname{osc}u<1/2\)). Otherwise take endpoints at levels \(A+u(x-h)+e\), \(A+u(x+h)+e\) with \(e>0\) smaller than the midpoint convexity defect. The opposite vertical middle has level \(B_0+[u(x-h)+u(x+h)]/2+e\) and lies in the shifted middle fibre. The total carry equals \(-1\). A convex function that agrees with zero on open intervals on both sides of a compact deformation must vanish throughout. Thus no nonzero localized shear, even a continuous one, retains this nonnegative-carry proof. Whether a smooth shear and a different height can gain area remains open.

**Constructive converse for a smooth isolated strip.** Let the horizontal interval have width at most \(1/2\), let \(0<f(x)<1/2\), and suppose \(|f'|\le L\) and \(f'\) is \(K\)-Lipschitz. On the entire strip, including its curved boundary in the horizontal direction, use the height
\[
 H(x,y)=4G(y-f(x))+(2+4L^2+K)x^2,
 \qquad G(s)=(s-1/4)^2\quad(0\le s\le 1/2)
\]
where \(G\) is continued periodically with period \(1/2\). This bounded height pays the full ordinary squared chord for every modular row of the strip. In particular the existence of an arbitrary bounded admissible height does permit nonaffine smooth translations of these saturated fibres.

Indeed the horizontal midpoint is ordinary because the strip width is at most \(1/2\) and the interval is open. Write \(s_i=y_i-f(x_i)\) for the endpoint offsets. The middle offset differs modulo \(1/2\) from their mean by \(\delta=(f(x_1)+f(x_2))/2-f((x_1+x_2)/2)\), with \(|\delta|\le K|x_1-x_2|^2/8\) by Taylor's inequality. The periodic \(G\) is \(1/2\)-Lipschitz and its gain at the ordinary mean of the two offsets is \((s_1-s_2)^2/2\). Therefore the gain of \(H\) is at least \(2(s_1-s_2)^2+(1+2L^2)(x_1-x_2)^2\). This dominates the physical squared chord by \(|f(x_1)-f(x_2)|\le L|x_1-x_2|\). Compatibility with rows involving the other components of the thirds-cut tile is a separate condition.

**Translated half-selectors.** Suppose instead that each fibre is a circle translate of a fixed measurable set \(E\) on which projection modulo \(1/2\) is one-to-one and onto up to null sets, and assume measurable bounded height. Couple endpoints by translating the same uniformly chosen member \(u\in E\). Taking the midpoint modulo \(1/2\) sends \(u\bmod (1/2)\) to a rotation thereof, irrespective of the wraps in the two physical representatives. This gives (1) with the vertical term replaced by the squared circle distance of the two translations. Local continuity on the circle follows from that inequality. On a sufficiently short interval use a single real lift to obtain the same energy estimate. This conclusion applies to a common translated template.

**COMPUTED.** The rational checker verifies the original-height failures for shifts in both directions at \(1/200\) and \(1/400\), the rotated-midpoint identity for a grid of offsets, the exact triangular dual weights, and a curved fibre example with the displayed explicit height. [Exact checks](../work/phase23_fibres_check.py)
