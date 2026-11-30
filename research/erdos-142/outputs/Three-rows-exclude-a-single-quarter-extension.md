# Three midpoint rows exclude a single quarter-orbit extension

**LEAN-CHECKED.** On the circle of circumference four, occupy every site of $(0,1)$ and $(2,3)$. Suppose a height obeys weak Jensen on every occupied modular midpoint row and is strictly convex on $(0,1)$. No individual site of either intervening **open** gap can be added, however its height is chosen. The old height may be nonquadratic and need not be bounded. [Circle theorem](QuarterArcSingleton.lean) · [Compiler transcript](../work/phase35_quarter_arc_lean.log)

Write $g(u)$ for the old height at $u$. Repeated-endpoint rows in both directions force the same height at $u+2$. Let a proposed extra site be $e=v+1$ or $v+3$, with $0<v<1$. The endpoints $v,v+2$ have $e$ as a midpoint, so $H(e)\le g(v)$. Choose
\[
 d=\min(v,1-v)/8,\qquad u_-=1-v+2d,\quad u_+=1-v-2d .
\]
Each of $v,u_-,u_+$ lies strictly between $d$ and $1-d$. At least one of $u_-,u_-+2$ forms, with $e$, a row centred at $d$. At least one of $u_+,u_++2$ forms, with $e$, a row centred at $1-d$. These are congruences modulo four; for $e=v+1$ the endpoint choices are $u_-+2,u_+$, and for $e=v+3$ they are $u_-,u_++2$.

Let $M=\max(g(d),g(1-d))$. Strict convexity makes each of the three interior values strictly less than $M$. The mixed row whose middle has height $M$ now requires $2M\le H(e)+g(u_\pm)<2M$. Thus allowing equality in the familiar four-cycle does not suffice. The three rows used here also connect its sites to other points of the old arcs.

**PROVED ON PAPER.** A finite nonconstant convex $g$ suffices. Choose $d$ smaller if necessary so that $[d,1-d]$ contains two points of different values. For a convex function nonconstant on a closed interval, every interior value lies strictly below the maximum of its endpoint values. To see this, an interior maximizer forces equality in the endpoint chord and forces the function to be affine over the whole interval; reaching the endpoint maximum in its interior then forces that affine function to be constant. The same three rows apply. This generalization is separate from the Lean theorem, which assumes strict convexity.

## Application to the retained ridge

**LEAN-CHECKED.** Fix the base level $n=w_1+w_2-(2-L)$ of any proposed unit-square point with $a=1-w_1>1/2$ and $n>e$, where $e$ is the positive ridge trim. Then $n<L-1/2$. At this level the two original one-bit tags are occupied on the whole interval $0<a<1/2$, since $n<L-1/2<h$ in the ridge parameter box. All those lifts lie on the primitive diagonal $x+y=(3-L+n)/2\bmod1$. The normalized coordinate $t=2-4x\bmod4$ sends them onto the two old arcs in the theorem. Any extension abscissa $a>1/2$ gives $t=v+1$ or $v+3$ with $v=2a-1\in(0,1)$. Strict convexity along either one of the corresponding old arcs at this level excludes the new point. This is a pointwise statement; it also excludes an inserted subset of zero area whenever the hypothesis on the original arc holds. [Physical ridge theorem](QuarterRidgeArc.lean) · [Compiler transcript](../work/phase35_quarter_physical_lean.log)

## A separate numerical-order obstruction for the fixed height

**LEAN-CHECKED.** For the actual old ridge rank, even one new tag at any such base fails by two rows without testing an arbitrary new height. Put $p=w+(1/2,-1/2)$ and $m=w+(1/4,-1/4)$ in base coordinates. Both are in the retained one-bit strip. The two old lifts over $p$ have the new site as a possible midpoint, so its height is at most $G(p)$. An ordinary same-tag row links the old $p$, the old middle $m$, and the new endpoint. Consequently weak Jensen requires $G(m)\le G(p)$.

Instead, with $n$ fixed and $J(a)=(C-a)(n/(C-a))^k$, the move from $p$ to $m$ increases $a$ by $1/4$. Since $a(p)\ge0$, $C\le1$, and $k\ge2$, one has $4J(a(p))\le3J(a(m))$. The scale chosen for the existing height is
\[
 j_{\min}=(C-1/2)(e/C)^k,\qquad
 G(w)=A+\frac{2(A+5)}{j_{\min}}J(a(w))+\tfrac12\lVert w\rVert^2 .
\]
Here $J(a(m))\ge j_{\min}$ and $A\ge0$. The rank contribution to $G(m)-G(p)$ is at least $(A+5)/2$, while the possible loss from the Euclidean energy is at most one. Hence $G(m)>G(p)$. The existing exponent-selection inequality excludes $k=0,1$. The Lean proof covers every allowed ridge parameter value, either new tag, and arbitrary values on proposed extension sites. [Fixed-rank theorem](QuarterWeakRidge.lean) · [Compiler transcript](../work/phase35_quarter_lean.log) · [Earlier four-row proof](QuarterShiftOddObstruction.lean)

