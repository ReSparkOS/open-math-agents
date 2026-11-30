# What pooling height intervals can certify on an integer torus orbit

**PROVED ON PAPER.** Fix a planar tile of area \(\theta\) with the local height regularity below. In its \(k\)-fold product, select the sum of the heights in **any union of \(J\) intervals**, with unrelated endpoints and widths. Suppose the resulting visit set in \([0,N)\) on a fixed torus slope is actually progression-free for almost every offset. Its selected Haar mass satisfies
\[
\boxed{\quad \mu\le C_0 J(k+1)\theta^k N^{-1/(k+1)}.\quad} \tag{1}
\]
The fixed constant \(C_0\) depends only on the planar tile and its height. This uses the progressions the orbit actually visits. No lower bound on all return distances, or a rule certifying that two different selected height intervals cannot interact, enters the hypothesis.

In particular, define \(\beta=\log_2(1/\theta)\). If \(\log_2 J=o(\sqrt{\log N})\), every sequence of such constructions has
\[
 \log_2(1/\mu)\ge (2\sqrt\beta-o(1))\sqrt{\log_2N}.
\]
When the tile also has the global modular chord-height property, as the fixed 358-trapezoid witness does, the one-slab lower construction has this same leading coefficient. The bound applies when an external progression-free set chooses the intervals. It also explains the outstanding role of genuinely exceptional offsets, treated below.

## A parity count valid at every slope and offset

Take \(b,a\in\mathbb R^D\). Write \(p_n=a+nb-w_n\in[0,1)^D\) for the orbit positions, with integer windings \(w_n\in\mathbb Z^D\). If \((i,w_i)\equiv(j,w_j)\pmod2\), then \(t=(i+j)/2\) is an integer and
\[
p_t=(p_i+p_j)/2.
\]
Indeed the averaged winds are integral and the averaged physical point already lies in the representative cube. If the entire visit mask is progression-free, at most \(2^{D+1}\) indices can fall in any one convex subset of the selected physical window. A union of \(J\) convex patches therefore contributes at most \(2^{D+1}J\) visits, for every individual offset and slope. [Earlier Lean-checked convex-patch bound](ConvexBohrMidpoints.lean)

This factor is sharp. At slope \((1/3,1/3^2,\ldots,1/3^D)\), offset zero, the box \([0,2/3)^D\) within the interval \([0,2\cdot3^D)\) visits exactly the \(2^{D+1}\) integers whose \(D+1\) ternary digits are zero or one. Their sums are carry-free, hence they form a cap. As an application, if a coordinate profile requires each of \(D\) coordinate heights to lie in an interval and each univariate window has at most two interval components, \(J\) such profiles retain at most \(2\cdot4^D J\) integers whenever the full mask is a cap. For \(D=O(\sqrt{\log N})\), a mask of size \(N^{1-o(1)}\) requires \(J=N^{1-o(1)}\) or more.

## Points far from a lower window boundary

Let \(S\subset[0,1)^2\) be a union of \(C\) convex physical pieces, \(0<\theta=|S|<1\). Take a bounded measurable height \(h\) whose midpoint gain on every ordinary row in each piece is at least the squared endpoint distance. On each piece assume \(h\) is convex and has gradient Lipschitz constant at most \(B\), uniformly over the finite collection of pieces. Let \(H(p)=\sum_{i=1}^k h(p_i)\). On each product piece its gradient still has Lipschitz constant \(B\) for Euclidean distance. The proof also works for a nonseparable \(H\) having the same upper curvature bound (independent of \(k\)) and the same squared-chord lower gain on product pieces.

Use half-open intervals \([s,t)\); other endpoint conventions give the same Haar estimate. A *deep* visit in such an interval has \(H\ge s+\delta\). Split the representative cube into \(m^{2k}\) grid cells of side \(1/m\) and take \(\delta=Bk/(4m^2)\). For two deep visits \(p,q\) in the same interval, product piece, grid cell and parity class, the orbit visits their physical midpoint. Convexity gives \(H((p+q)/2)<t\), while the gradient bound gives
\[
 H((p+q)/2)\ge \frac{H(p)+H(q)}2-\frac B8\|p-q\|_2^2\ge s.
\]
This follows by integrating the derivative along the segment from the midpoint to each endpoint. Hence the midpoint is selected, contradicting progression-freeness when their indices differ. For every successful offset the total number of deep visits is at most \(2J(4C)^k m^{2k}\). If pieces are specified only up to null sets, discard the finitely many null offset events whose sample hits an exceptional set before applying this count. The finite counting step, from the local midpoint error to the cardinality of the deep part, is Lean-checked. [Deep visit theorem](PooledWindowMidpoints.lean) · [Axiom report](../work/phase32_offsets_lean.log)

All remaining visits belong to the \(J\) bottom bands of thickness \(\delta\). With the other \(k-1\) blocks fixed, the strong-convexity radial slab lemma bounds each first-block section by \(C\pi\delta/2\). The remaining blocks are in \(S\), so these bands have total Haar mass at most \(JC\pi\delta\theta^{k-1}/2\). [Radial slab proof and assumptions](Short-torus-returns-and-heavy-height-slabs.md)

For a fixed slope and fixed choice of the windows, Haar averaging over offsets gives exactly \(N\) times the selected band's mass as the expected visit count. Thus
\[
 \mu\le \frac{JC\pi B k}{8m^2}\theta^{k-1}
       +\frac{2J(4C)^k m^{2k}}N. \tag{2}
\]
Set \(X=[N(\theta/(4C))^k]^{1/(2k+2)}\). If \(X\ge2\), choose \(m=\lfloor X\rfloor\), so \(X/2\le m\le X\). Both terms are at most constant multiples of \(J(k+1)\theta^k X^{-2}\), and \(X^{-2}\le(4C/\theta)N^{-1/(k+1)}\). If \(X<2\), use \(\mu\le\theta^k\) and \(N^{1/(k+1)}<16C/\theta\). This proves (1). For a density with log loss \(O(\sqrt{\log N})\), the trivial bound already forces \(k=O(\sqrt{\log N})\). Apply \(\beta(k+1)+(\log_2N)/(k+1)\ge 2\sqrt{\beta\log_2N}\) in (1).

**Fixed-window exceptional offsets.** Suppose actual progression-freeness is required only on a set of offsets of Haar probability \(g>0\). Their conditional *average number* of visits, divided by \(N\), is bounded by the right side of (2) with its first term divided by \(g\): deep points obey the same deterministic bound, and the conditional expected bottom-band count is at most its unconditional expectation divided by \(g\). Thus the same coefficient bound holds when \(\log_2(1/g)=o(\sqrt{\log N})\). This statement concerns retained output on successful offsets, not the full Haar mass of a window that fails elsewhere.

**Current planar witness.** For the fixed 358-trapezoid inner tile, intersect its pieces with the finitely many affine old and tag branches. On an old branch the witness height is a quadratic in the ordinary sum and folded coordinate. On each new branch the height is an affine-coordinate pullback of a constant plus energy and a fixed multiple of \(n^m/(C'-a)^{m-1}\), with \(C'-a\ge C'-1/2>0\). These functions have bounded Hessian on the closures of the bounded pieces. The fixed positive trim matters: this verifies a finite \(B\) for the stated witness and makes no assertion uniform in the vanishing-trim limit. The actual area of the inner witness is the appropriate \(\theta\) in (1). [Physical height](RidgeTile.lean) · [Trapezoid and coefficient audit](Ridge-fine-integer-lower-bound.md)

## Choosing the windows after the sample

**PROVED ON PAPER.** Suppose now the slope and the offset are independent and Haar-uniform on the torus. The \(N\) positions are pairwise Haar-independent: for two distinct indices the homomorphism from slope and offset to their two positions is surjective because multiplication by a nonzero integer on a torus is surjective. Let a fixed measurable score be evaluated at visits in a tile of mass \(q\). For *every* data-dependent union of at most \(J\) intervals in that score, the positive discrepancy (visits minus \(N\) times the actual Haar mass) is bounded by a single random variable \(Z\) with
\[
 \|Z\|_2 \le (1+\lceil\log_2 N\rceil)\sqrt{2JNq}+2Jq. \tag{3}
\]

For the proof, condition the one-point score distribution on tile membership. Split it into uniform quantiles. At atoms, independent auxiliary uniform numbers split ties, which preserves pairwise independence and represents each original score interval by one quantile interval. Null gaps and endpoints can be handled by the usual nondecreasing quantile function. At each dyadic level the bin counts \(X_I\) have means \(Nq|I|\), and \(\sum_I\operatorname{Var}(X_I)\le Nq\) by pairwise independence. Round a union of \(J\) intervals outward to the grid at depth \(h=\lceil\log_2 N\rceil\), adding at most \(2Jq/2^h\) of mass. Its maximal dyadic subintervals number at most \(2J\) per level. At any one level Cauchy–Schwarz bounds their total excess by \(\sqrt{2J}\,[\sum_I (X_I-Nq|I|)^2]^{1/2}\), simultaneously for every selection of the bins. Sum the \(h+1\) bounds in \(L^2\) and add the rounding error. This proves (3), including variable widths and positions chosen after seeing the entire orbit.

Combining (3) with the deterministic deep bound controls arbitrary learned windows whenever the *resulting full visit mask* is a cap. Apply (3) only to the bottom bands of thickness \(\delta\), whose total mass has the same upper bound as before; all other visits satisfy the deterministic counting argument. For \(T\) candidate slope/offset pairs, each with the joint Haar marginal, the \(L^2\) norm of their maximum discrepancy is at most \(\sqrt T\) times (3). Arbitrary dependence among the trials is allowed. A menu of \(R\) prefixed scores with the same curvature and piece bounds costs another factor \(\sqrt R\). Thus \(TRJ\le N^{1-\epsilon}\) and \(\log J=o(\sqrt{\log N})\) make the discrepancy \(o(N\exp[-C_1\sqrt{\log N}])\) in mean and with probability tending to one, for every fixed \(C_1\). On this random design the same leading barrier holds even when the best successful sample and its bands are chosen after all trials. This does not entail a bound on every deterministic, exceptional slope/offset pair.

If the optimizing \(X\) is below 2 in this learned-window setting, apply the same fixed-set variance bound to all visits to the tile, of mass \(q\). For conditional successful offsets of probability \(g\) the corresponding direct upper bound is \(q/g\).

A stronger fixed-mask result uses outer polytopes and needs only convex sublevel sets. [Nested convex windows](Nested-convex-shells-and-integer-visit-density.md)

**Scope.** The window must select all visiting integers at its chosen height levels; discarding individual members of a progression invalidates the parity count. Disjoint external windows with exponentially many intervals on the square-root scale, rare deterministic alignments, and the unrestricted integer extremal problem remain open here. The general positive-retention theorem for arbitrary deletions gives a different exponent-level guarantee. [Adaptive thinning theorem](Actual-torus-returns-after-adaptive-thinning.md)


**COMPUTED.** Seven box examples attain the parity bound. The exact checker verifies the local midpoint estimate on 381 same-parity pairs, tests 5,461 height-window families and checks nine postselection second moments with exact arithmetic. [Checker](../work/phase32_offsets_windows.py) · [Transcript](../work/phase32_offsets_windows.log)
