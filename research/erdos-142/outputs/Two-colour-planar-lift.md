# A planar test for stacks of full vertical half-intervals

**PROVED ON PAPER.** Let \(P=P_0\sqcup P_1\) be a measurable subset of the planar unit torus, with a specified colour on each point. Put \(I_0=(0,1/2)\), \(I_1=(1/2,1)\) and form

\[
S=(P_0\times I_0)\cup(P_1\times I_1).
\]

Call a bounded measurable height admissible if every modular midpoint row has height gain at least the squared Euclidean distance between its endpoints, in ordinary unit-cube representatives. This includes rows with coincident endpoints. The following two conditions are equivalent, up to removing a null set of base points when sections require it.

1. The three-dimensional stack admits such a height.
2. There is a bounded measurable planar height \(H\) satisfying, for **every** \(p,q,r\in P\) with \(p+q=2r\pmod1\),

   \[
   H(p)+H(q)-2H(r)\ \ge\ \|p-q\|^2+
       \tfrac14\mathbf 1_{\{p,q\text{ have different colours}\}}.
   \]

Only the endpoint colours determine the extra cost. The volume is \(|P|/2\). The argument is independent of the planar shape and allows different height formulas on the two colours.

## From a stack to a planar height

**PROVED ON PAPER.** Let \(H(p)\) be the essential supremum of the stack height on the vertical fibre over \(p\). This is measurable, by testing whether the fibre above each rational height has positive length. Fix a planar row and choose a middle height coordinate \(v\in I_{\mathrm{colour}(r)}\) where the height is arbitrarily close to \(H(r)\). We can avoid any prescribed finite set of \(v\)'s in making this choice.

For endpoint fibres of the same colour, the equation \(a+b=2v\pmod1\) has a positive-length interval of solutions in the two fibres whenever \(2v\not\equiv0\pmod1\). Choose endpoints whose heights are at most their respective essential suprema. The three-dimensional inequality then gives the planar gain by dropping the vertical squared distance and letting the middle height approach \(H(r)\). This works also when \(p=q\). As a result, two planar points differing by a half-period still satisfy the required weak, repeated-endpoint inequalities.

For opposite colours, put the lower endpoint first. Except when \(2v\equiv1/2\pmod1\), its congruence class has a unique representative \(w\in(1/2,3/2)\). The solutions with \(a\in I_0,b\in I_1,a+b=w\) have

\[
\max(0,w-1)<a<\min(1/2,w-1/2).
\]

Their supremal separation \(b-a\) is \(\min(w,2-w)\ge1/2\). There is a positive-length interval of solutions arbitrarily close to that supremum. Removing the null exceptional sets for the endpoint heights still leaves a solution. Taking limits in the stack inequality gives the extra \(1/4\).

## An explicit lift back to three dimensions

**PROVED ON PAPER.** More generally suppose the planar test holds with any fixed \(c>0\) in place of \(1/4\). Set

\[
L=\max(1,1/c),\qquad
g(z)=2\big((z\bmod\tfrac12)-\tfrac14\big)^2,\qquad
h(p,z)=L H(p)+g(z).
\]

For same-colour endpoints, let \(u,v\in(0,1/2)\) be their folded vertical coordinates. The folded middle is \((u+v)/2\) whichever vertical half contains it. Thus the gain of \(g\) is precisely \((u-v)^2\), the squared vertical distance of the physical endpoints. This calculation covers coincident endpoints and either modular middle.

For opposite-colour endpoints write the vertical coordinates as \(a=u\), \(b=v+1/2\). Let \(m\) be any allowed vertical middle. Direct expansion gives

\[
(a-b)^2-\big[g(a)+g(b)-2g(m)\big]=
\begin{cases}
2v & u+v<1/2,\\
1-2u & u+v>1/2 .
\end{cases}
\]

Indeed the folded middle equals \((u+v+1/2)/2\) in the first case and \((u+v-1/2)/2\) in the second. At equality both modular middles lie on excluded boundaries. The deficit is at most one. Since \(Lc\ge1\), the planar height supplies that much extra gain. The planar squared distance is preserved because \(L\ge1\). In particular the necessary value \(c=1/4\) gives the explicit multiplier \(L=4\). An additive constant can make the resulting bounded height nonnegative.

**Scope of the null-set convention.** If the starting height has measurable sections everywhere, the argument applies pointwise on the entire specified base. For completed Lebesgue measurability, remove the exceptional null set of base points where the sections or their integrals are undefined. If the original vertical sections agree with the designated open halves up to null sets, the necessity argument is unchanged on the remaining base, since it uses positive-length endpoint and middle choices. The converse constructs the exact stack with open halves over that base. Adding arbitrary boundary points can introduce new rows and requires a separate check.

## Where a colour switch can occur

**PROVED ON PAPER.** On any connected open region \(U\) where \(P\) has full measure, the colour is essentially constant. This includes adjacent open polygons separated only by their omitted common edge.

In a local coordinate ball in \(U\), extend \(H\) over the null complement of \(P\). For every fixed small increment \(t\), the ordinary midpoint inequality \(H(x-t)+H(x+t)\ge2H(x)\) holds for almost every eligible \(x\). Convolution with a smooth nonnegative approximate identity gives bounded midpoint-convex smooth functions on smaller balls. They are convex there. The original uniform bound gives a common local Lipschitz bound on each still smaller ball, so a subsequence converges locally uniformly to a continuous convex function agreeing almost everywhere with \(H\).

Choose a ball small enough that this representative has oscillation less than \(c/2\). If both colours occur in positive measure there, almost every pair of opposite-colour endpoints and its midpoint all lie in the set where the representative agrees with \(H\). The assertion about midpoints follows by Fubini and the invertibility of \(q\mapsto(p+q)/2\) in a local chart. Their height gain is strictly less than \(c\), contradicting the planar test. Thus each such ball has one colour almost everywhere. Overlap and connectedness give the assertion on \(U\).

## Applying the criterion to a shape search

**PROVED ON PAPER.** For a proposed split \(P_0,P_1\), one can check a planar midpoint row against a single extra cost for opposite-colour endpoints. Choosing planar pieces and polynomial formulas for \(H\) makes this a finite list of polynomial inequalities on the corresponding endpoint and middle chambers. A finite-grid success still requires a continuum verification. Once the planar inequalities hold, the displayed lift gives an admissible three-dimensional height without a further search over vertical coordinates.

If the two colours have positive ordinary Euclidean separation \(\rho\) and the union already admits a planar height \(H_0\), then \((1+c/\rho^2)H_0\) passes the test. This supplies a simple construction for separated colour components. Every full-half stack beating \(7/48\) would require \(|P|>7/24\), and beating the three-dimensional record threshold would require \(|P|>2(7/24)^{3/2}\).

**COMPUTED.** The standard-library checker verifies the vertical polynomial identities by exact rational interpolation on each branch, for both possible middle halves. [Rational checker](../work/phase8_two_colour_lift.py)
