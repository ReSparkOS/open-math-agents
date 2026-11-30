# Projecting a three-dimensional tile with saturated circle fibres

**PROVED ON PAPER.** Let \(A\subseteq\mathbb T^2\) and \(E\subseteq A\times\mathbb T\) be Borel sets, where \(\mathbb T=\mathbb R/\mathbb Z\). Suppose that for every \(x\in A\) the fibre \(E_x\) contains exactly one member of almost every antipodal pair \(\{v,v+1/2\}\). For any bounded Borel midpoint height \(H\) on \(E\), its **ordinary conditional mean** gives a planar height whose gain pays both the base chord and the squared Wasserstein distance between the endpoint fibre distributions. These distributions use the ordinary representatives in \([0,1)\). This strengthens the available height inequality for this class. The existing essential-supremum proof gives the planar height-existence and volume ceiling for arbitrary half-length fibres. [Earlier half-length projection theorem](Stacking-planar-slices.md)

Fubini gives \(|E|=|A|/2\). Consequently the supremum of the volumes of these three-dimensional tiles is **exactly one half** the supremum of admissible planar areas. The reverse inequality follows by taking \(A\times(0,1/2)\), with height \(h(x)+2v^2\): every vertical midpoint equation within that half-interval holds in ordinary real coordinates. If the selector hypothesis holds for almost every \(x\in A\), the result applies to the full-measure subset of such \(x\). When using completed Lebesgue measurability one may first restrict to the full-measure set of base points with measurable versions of the sections and sectional integrals.

**COMPUTED.** To improve the shifted planar coefficient by a tile of this class, its projected planar area would have to exceed \(2\theta^{3/2}\in(0.31933,0.31934)\), where \(\theta=4823/18432+(43/768)\log(43/24)\). Such a projection would already improve the planar result. [Verified planar area bounds](ShiftedCutConstant.lean) · [Exact arithmetic](../work/phase20_stack_selectors.py)

## A matching on each dyadic grid

**PROVED ON PAPER.** Call a set with one member of each antipodal pair a *selector*. For \(N=2^k\), \(k\ge1\), let \(S,T\subseteq\mathbb Z/N\mathbb Z\) be any two selectors. There is a bijection \(f:S\to T\) for which the sums \(s+f(s)\) run through an entire parity class exactly once.

At \(N=2\) this follows from the singleton sets. On each orbit of addition by \(N/4\), a selector contains two adjacent points, since it chooses exactly one of each pair of opposite points. There is a unique selected start \(s\) whose successor \(s+N/4\) is also selected. Project the starts modulo \(N/2\). The projection is injective and the projected starts form a selector in that smaller cyclic group, as there is one per residue modulo \(N/4\). Apply the induction hypothesis there. Lift each matched pair of starts \(s,t\), matching \(s\) to \(t\) and \(s+N/4\) to \(t+N/4\). The two sums are exactly the two lifts of the projected sum. Taking both lifts of an entire parity class gives one entire parity class modulo \(N\).

**COMPUTED.** The independent checks test the returned pairs as a bijection and their actual sums as a parity class. They check every ordered selector pair through \(N=16\), including 65,536 pairs at that size, and 100 deterministic samples each at the next six powers of two. [Checker](../work/phase20_stack_selectors.py) · [Transcript](../work/phase20_stack_selectors.log)

## A coupling with uniform sum on the circle

**PROVED ON PAPER.** Given any two measurable selectors \(S,T\subseteq\mathbb T\) up to null sets, there is a pair of random variables \((X,Z)\) whose respective laws are normalized Lebesgue measure on \(S,T\), such that \(X+Z\) is Haar-uniform on \(\mathbb T\).

First take selectors which are unions of half-open dyadic cells of width \(1/N\). Choose a uniformly random matched cell pair from the grid theorem. Independently choose \(U\) uniform in \([0,1/N)\) and add the *same* \(U\) to the left endpoints of both cells. Each marginal is uniform on its selector. Conditional on the pair, the sum is uniform on the arc of length \(2/N\) starting at its grid sum. The starts form a parity class, so these arcs partition the circle, up to their endpoints.

Approximate each measurable selector in measure by dyadic selectors. Explicitly, approximate its restriction to \([0,1/2)\) by a union of dyadic cells and choose the antipodal complements on \([1/2,1)\). This gives total-variation convergence of the normalized laws. The corresponding couplings on the compact torus \(\mathbb T^2\) have a weakly convergent subsequence. The two projections and addition are continuous, so the limiting marginals have the stated distributions and the limiting sum is uniform.

## Descent of the height

**PROVED ON PAPER.** Write \(0\le H\le M\) for a height on \(E\) and put \(h(x)=2\int_{E_x}H(x,v)\,dv\). This is a measurable function taking values in \([0,M]\). Fix a planar row \(x+z=2y\). Couple the two endpoint coordinates \(X\in E_x\), \(Z\in E_z\) by the preceding theorem. The uniform sum \(X+Z\) has an almost surely unique midpoint \(Y\in E_y\), since \(E_y\) is an antipodal selector. This midpoint is uniform on \(E_y\): doubling maps its normalized measure to Haar and is injective there up to null sets. A measurable inverse can be chosen directly from the two half-interval inverse branches of doubling. The coupled triple therefore lies in \(E\) and satisfies a three-dimensional midpoint equation almost surely. Taking expectations gives
\[
 h(x)+h(z)-2h(y)\ \ge\ \|x-z\|^2+
    \mathbb E\big[(\operatorname{rep}X-\operatorname{rep}Z)^2\big]
 \ \ge\ \|x-z\|^2.
\]
The couplings can be chosen separately for each fixed row. Only the explicitly defined function \(h\) must be measurable across base points.

**PROVED ON PAPER.** Let \(\mu_x\) be the law of the ordinary representative in \(E_x\) and \(m_x=\int v\,d\mu_x(v)\). By the definition of quadratic Wasserstein distance and Jensen's inequality the last expectation is at least \(W_2(\mu_x,\mu_z)^2\ge(m_x-m_z)^2\). Thus the same projected height even pays the full squared chord between \((x,m_x)\) and \((z,m_z)\).

On a convex open portion of the planar base in an ordinary chart, \(g(x)=h(x)-2\|x\|^2\) is bounded locally and midpoint convex, hence convex. Also
\[
 W_2(\mu_x,\mu_z)^2\le g(x)+g(z)-2g((x+z)/2).
\]
In particular the fibre laws vary continuously in ordinary \(W_2\) there. If finitely many fibre laws are used, the law is constant on each connected open component. More quantitatively, on a unit-speed straight segment in this open set, for every partition \(a=t_0<\cdots<t_k=b\),
\[
 \sum_{j=1}^k \frac{W_2(\mu_{t_{j-1}},\mu_{t_j})^2}{t_j-t_{j-1}}
 \le \tfrac12\big(g'_-(b)-g'_+(a)\big).
\]
Indeed, divide the convexity gap on each interval by its length. The result is half the difference of the right and left half-interval secant slopes, bounded above by half the increase in one-sided derivative over that interval. Summing and using monotonicity of these derivatives gives the estimate.

**PROVED ON PAPER.** There is also a quantitative version for pruned fibres. Suppose each actual fibre is contained in a measurable reference selector \(S_x\), and let \(e_x=2|S_x\setminus E_x|\) be the removed fraction. Extend \(H\) by zero to the missing points before averaging. For any row, put \(e=\min(1,e_x+e_y+e_z)\) and \(c=\|x-z\|^2\). The same coupling misses at least one actual point with probability at most \(e\). The height difference on the entire reference triple is bounded below by \(-2M\), and on the retained event by \(c\). Hence \(h(x)+h(z)-2h(y)\ge c-e(c+2M)\). The bound explicitly depends on the size of the available height.

**PROVED ON PAPER.** Antipodal occupancy matters for this coupling argument. Take both endpoint fibres \((0,1/2)\) and take the middle fibre \((0,1/4)\cup(1/2,3/4)\), each of measure \(1/2\). For any coupling of uniform endpoint coordinates their ordinary sum belongs to \((0,1)\) and has mean \(1/2\). The representative of twice a uniform middle coordinate is uniform on \((0,1/2)\) and has mean \(1/4\). The row cannot have all three claimed marginals. Both fibre shapes are individually admissible: for the second take \(2(v\bmod 1/2)^2\). Endpoints with different half-period tags have their doubled midpoint in \((1/2,1)\), where no doubled middle is available. For equal tags the folded midpoint equation is ordinary and the height gain equals the squared endpoint distance.
