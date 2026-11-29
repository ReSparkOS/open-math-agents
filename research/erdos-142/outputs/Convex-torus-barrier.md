# Which convex torus blocks admit a midpoint height?

**LEAN-CHECKED — Classification.** Let $S$ be an open convex set of representatives in a real inner-product space, and let $L$ be an additive period subgroup. A real height on $S$ can satisfy
$$
h(x)+h(z)-2h(y)\ \ge\ \|x-z\|^2
\quad (x,y,z\in S,\ x+z-2y\in L)
\tag{1}
$$
if and only if no two distinct points of $S$ differ by a vector $w$ with $2w\in L$. When this condition holds, the explicit height $h(x)=2\|x\|^2$ works. For bounded representatives this height is bounded and measurable, as required in the torus construction. The necessity proof allows an arbitrary real-valued height. The norm in (1) is the ordinary distance between representatives, and the relation includes coincident endpoints. [Lean theorem](ConvexTorusBarrier.lean) · [Elsholtz–Hunter–Proske–Sauermann, Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2)

**PROVED ON PAPER — Sharp volume barrier, finish line C.** In $[0,1)^d$ with $L=\mathbb Z^d$, every such convex block has volume at most $2^{-d}$. The open half-cube $(0,1/2)^d$ with $h=2\|x\|^2$ attains this volume. Consequently the largest convex planar block has area $1/4$ and the largest convex three-dimensional block has volume $1/8$. The published planar construction uses several polygons and reaches arbitrarily close to $7/24$. Its optimality among general measurable sets remains open.

## The local dual

**LEAN-CHECKED.** Suppose $x,x+w\in S$, $w\ne0$ and $2w\in L$. Openness permits a positive integer $n$ large enough that $x+(1+1/n)w\in S$. Convexity puts the whole chain $p_j=x+jw/n$, $0\le j\le n+1$, inside $S$. Write $h_j=h(p_j)$. Every consecutive triple gives
$$
h_{j-1}+h_{j+1}-2h_j\ \ge\ c,\qquad c=4\|w\|^2/n^2>0,\quad 1\le j\le n.
$$
The modular relation also admits $(p_n,p_0,p_n)$ and $(p_1,p_{n+1},p_1)$. These give $2(h_n-h_0)\ge0$ and $2(h_1-h_{n+1})\ge0$. Give every ordinary row weight one and the two wrapped rows weight one half. Every height coefficient cancels; the result is $0\ge nc>0$. This is a nonnegative Farkas dual for **every** chain length. Conversely, $(x+z)/2$ belongs to a convex $S$. Any candidate modular middle $y\in S$ has the same double as that point and must equal it under the packing condition. The parallelogram identity then gives equality in (1). [Universal chain and classification](ConvexTorusBarrier.lean)

**PROVED ON PAPER.** Every orbit under the half-translations $\{0,1/2\}^d$ contributes at most one point to an admissible open convex set. Integrate that capacity-one inequality over $u\in[0,1/2)^d$; the $2^d$ cells $u+b/2$ partition the unit cube. The constant dual weight one gives $|S|\le2^{-d}$. The same argument gives one $2^{-d}$-th of the covolume in any full-rank period lattice. Convex sets with boundary included obey the same measure bound by passing to the interior; boundary contacts may satisfy (1).

## How much can be missing from a convex set?

**PROVED ON PAPER — Stability for arbitrary measurable supports.** Let $S\subseteq K\subseteq[0,1)^d$, where $K$ is convex, $S$ is measurable, and $S$ admits any height satisfying (1). Put $\theta=|S|$, $\eta=|K\setminus S|$. For every integer $n\ge2$,
$$
2(\theta-2^{-d})\ \le\
\big[(3^d-1)(n+2)-2\big]\eta+\frac{d\,3^{d-1}}n.
\tag{2}
$$
This also applies when the height is only weakly midpoint-convex on coincident endpoints and strictly midpoint-convex on distinct endpoints: the finite sum of the strict gains is positive without any uniform gap.

**PROVED ON PAPER.** For each nonzero $w\in\{-1/2,0,1/2\}^d$, write $A_w=K\cap(K-w)$ and $A_{w,n}=K\cap(K-(1+1/n)w)$. For every $x\in A_{w,n}$ the entire chain is in $K$. The local dual forces at least one point of that chain to belong to $K\setminus S$. A union bound over the $n+2$ translates of the missing set gives $|A_{w,n}|\le(n+2)\eta$.

**PROVED ON PAPER.** On each coordinate line a convex $K$ has an interval section. Translating along coordinate $i$ by $t$ loses at most $|t|$ of its volume, by integrating the lost section lengths over a projection of measure at most one. For $d=1$ the projection factor is one. Decomposing a general translation into its coordinate steps gives the one-sided bound $|K\setminus(K-u)|\le\|u\|_1$. Hence $|A_w|\le(n+2)\eta+\|w\|_1/n$.

**PROVED ON PAPER.** For $u\in[0,1/2)^d$, let $k(u)$ count the lifts in $K$. Summing $|A_w|$ counts each ordered pair of distinct occupied lifts exactly once. Thus
$$
\sum_{w\ne0}|A_w|=\int k(k-1)\,du\ \ge\ 2\int(k-1)\,du=2(|K|-2^{-d}).
$$
There are $3^d-1$ signed shifts. Their $\ell^1$-norms sum to $d3^{d-1}$. Substitute $|K|=\theta+\eta$ and rearrange to obtain (2). Equivalently, give weight one to the ordered-pair lower bound and weight one to each directional upper bound; every overlap variable cancels. The certificate records these rational dual weights and the referee script checks every lift occupancy pattern in dimensions two and three.

**COMPUTED — Rational consequences of (2).** At $\theta\ge7/24$ in dimension two, choose $n=144$. Every convex container then has at least $1/27{,}984$ of missing area. In dimension three, $(7/24)^{3/2}>5/32$. At or above that target choose $n=864$; the missing volume is strictly greater than $1/720{,}448$. These are absolute fractions of the unit cube. The scripts check the constants by rational arithmetic. [Certificate](../work/convex-barrier-certificate.json)

## Height-shaped supports and triangles

**PROVED ON PAPER — A separate barrier for nonconvex sets.** The sharp bound $2^{-d}$ also holds for an arbitrary measurable $S$ if its height is quasiconvex along signed half-shift directions on the selected points: whenever three points of $S$ occur in order on such a line, the middle height is at most the maximum of the two outer heights. No condition on the missing points is required. This covers ordinary globally convex or quasiconvex heights restricted to sparse supports.

**PROVED ON PAPER.** If the set $A=\{x:x,x+w\in S\}$ has positive measure for some signed half-shift $w$, translation continuity of $\mathbf1_A$ in $L^1(\mathbb R^d)$ gives $a=x$, $b=x+tw$, $c=x+2tw$ all in $A$ for some $0<t<1/2$: the intersection of $A,A-tw,A-2tw$ has positive measure for all sufficiently small $t$. Put $a'=a+w,\ b'=b+w$. Coincident endpoints force $h(a)=h(a')$ and $h(b)=h(b')$. Both $c$ and $a'$ lie on the segment from $b$ to $b'$; quasiconvexity gives $h(c),h(a')\le h(b)$. This contradicts strictness on $a,b,c$. Every such overlap is null, so integrating the orbit inequality gives the same ceiling. The four-row algebraic contradiction is separately formalized. [Lean local dual](ConvexTorusBarrier.lean)

**PROVED ON PAPER — Exact triangle optimum.** A single open triangle in the two-dimensional representative square has maximum admissible area **$1/6$**. More generally, an open $d$-simplex has volume at most $1/\binom{2d}{d}$. For an open convex $S$, take $D=S-S$ and $P=D/2$. Then $P-P=D$, so $P$ packs under the half-lattice as well. Its volume is at most the half-lattice covolume; equivalently $|D|\le1$. For the standard simplex, in the orthant with $j$ positive coordinates the positive coordinates of $D$ sum to at most one and the absolute negative coordinates also sum to at most one (boundaries have measure zero). Summing these product-simplex volumes yields $|D|/|S|=\sum_j\binom dj^2=\binom{2d}{d}$. The ratio is affine-invariant. In the plane the bound is attained by the interior of the triangle with vertices $(1/3,0),(2/3,1/3),(0,2/3)$ and height $2(x_1^2+x_2^2)$. The verifier checks every possible half-lattice translate for interior intersection using the three side normals. This last argument uses standard difference-body lattice packing.

## Connection to the record criterion

**PROVED ON PAPER.** For the fixed-dimensional torus construction with squared-distance cost, $\theta\le2^{-d}$ already rules out $\theta>(7/24)^{d/2}$ in the convex class. Optimizing or relabeling integer heights on a *full rectangular grid sample* of such a convex block also cannot rescue the cap-and-density criterion. Indeed, let $M=\prod_i m_i$, and suppose the sample has density at least a fixed $\delta>0$. Along the coordinate with largest $m_i$, averaging the fibres gives one containing at least $\delta m_i$ grid points. Convexity makes these points consecutive in representative order. On any $2r+1$ of them an integer height of strict gain at least one requires $2H\ge r(r+1)$. Hence $H\gg_{\delta}(\max_i m_i)^2\ge c_{\delta}M^{2/d}$. This reasoning allows a different integer height at each mesh. The density of a full grid sample of a fixed bounded convex body tends to its volume as every $m_i\to\infty$, also for translated grids, because its boundary has measure zero. Thus $\gamma\log(1/\theta)\ge\log4>\log(24/7)$ in this class. The half-cube on comparable grid sides attains the exponents. The assertions concern the specified construction and give no new bound on unrestricted $r_3(N)$. [Lean certificate for the integer cap on a progression](HeightCurvature.lean)

**PROVED ON PAPER — Mixing convex block types.** For a finite collection of fixed convex types with limiting densities $\theta_i>0$, dimensions $d_i$, and frequencies $f_i$, write $a_i=\log(1/\theta_i)$. If the common available cap is $H$, the preceding fibre argument bounds the log modulus contributed by a factor of type $i$ by $(d_i/2)\log H+O_i(1)$. Its density loss satisfies $a_i\ge d_i\log 2$. Consequently $\sum f_i a_i/\sum(f_i d_i/2)\ge\log 4$. A mixture of these convex types therefore obeys the same barrier in the product-density and summed-cap construction.

## Reproduction and adversarial checks

**COMPUTED.** From the directory containing `work` and `outputs`, run the two commands below. The first uses Python's standard library. The second uses NumPy and SciPy to find LP solutions and verifies each primal or dual witness using exact fractions. It shares no search routines with the first. Running Python with normal assertions enabled is required.

~~~sh
python work/convex_barrier_search.py --output work/convex-barrier-certificate.json
python work/convex_barrier_referee.py work/convex-barrier-certificate.json
~~~

**COMPUTED.** Both implementations exhaust *all* subsets on cyclic groups of orders four through ten, allowing arbitrary heights and allowing each doubled fibre to tie. The unrestricted maxima in that order are $3,3,4,4,5,5,6$. One implementation deletes exposed doubled fibres; removed heights may be taken in decreasing powers of three, so a deletion order supplies strict midpoint gains. A nonempty undeletable remainder contradicts the existence of a highest-height fibre. The other implementation builds all modular midpoint rows directly and verifies a rational primal or infeasibility dual for every subset. The universal chain dual has normalized contradiction one at each tested $n=2,\ldots,8$. The triangle enumerations cover every triple of grid vertices for each denominator from two through eight. [Exact results](../work/convex-barrier-certificate.json) · [Search](../work/convex_barrier_search.py) · [Independent verifier](../work/convex_barrier_referee.py)

**PROVED ON PAPER — Assumption checks.** The closed interval $[0,1/2]$ can include both endpoints with height $2(x-1/4)^2$: their heights tie, and the only extra modular middles are exchanges of the two endpoints of the interval for coincident-endpoint triples. Thus the exact pointwise classification uses openness. For an unconstrained nonconvex example take $(0,1/8)\cup(1/2,5/8)$ with height $2(x\bmod 1/2)^2$. Same-component endpoints reduce to ordinary midpoints after folding; for cross-component endpoints the middle's folded coordinate belongs to $(1/4,3/8)$, outside the set. This example has positive half-translate overlap. Both examples pass an exhaustive representative-distance check on a rational grid. Null boundaries, multiple pieces and positive-measure holes have different roles in these results.

**LEAN-CHECKED.** The classification and local duals were checked in Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In the matching Mathlib environment run `lake env lean ConvexTorusBarrier.lean` on the source. The project was pinned to formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The covolume bound is formalized as `measure_le_fundamental_domain`. Its specialization to the coordinate half-cube, the triangle calculation and the stability argument (2) are given above on paper. [Source](ConvexTorusBarrier.lean) · [Build transcript](../work/convex-torus-barrier-build.log)
