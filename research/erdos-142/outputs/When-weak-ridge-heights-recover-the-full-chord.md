# When a weak midpoint height recovers the squared chord bound

**PROVED ON PAPER.** The old folded quadratic and the ridge height have the following property. If they obey the weak modular midpoint inequality on an open enlargement of their physical charts, then every compact interior restriction of that enlargement supports a height paying the full squared physical chord. In particular a weak enlargement of area above a given threshold would provide a squared-chord construction above the same threshold. The result holds for arbitrary choices of open subsets within the formula domains below. It gives no numerical upper bound on the best such choice.

## Which equality rows survive a change of height?

Give each point of the torus $\mathbb T^d$ its representative in the fundamental cube. We work inside open charts in the interior of the cube. Suppose $H\ge0$ is continuously differentiable on each such chart, and for every three occupied points satisfying $x+z=2y$ in the torus,
\[
                    H(x)+H(z)\ge2H(y).
\]
This includes the rows with $x=z$. Define $F(t)=t+t^2$, and write the first jet of $H$ at $p$ as the pair $(H(p),\nabla H(p))$ of its value and physical gradient. A bounded-below height can first be shifted to be nonnegative.

**PROVED ON PAPER.** A modular row with distinct endpoints has zero gain for $F\circ H$ if and only if all three first jets coincide. In particular it suffices to check whether any single first-jet fibre contains a proper modular progression.

Indeed with $a=H(x), b=H(y), c=H(z)$ the inequality $a+c\ge 2b$ gives
\[
 F(a)+F(c)-2F(b)\ \ge\ (a+c-2b)+(a-c)^2/2 .
\]
Equality to zero forces $a=b=c$. At such a row the original gap has a local minimum. Keeping $z$ fixed, move $x$ by $2tv$ and $y$ by $tv$ for an arbitrary Euclidean direction $v$. For sufficiently small $|t|$ the physical charts are unchanged and the modular row remains exact. Differentiating at $0$ gives $(\nabla H(x)-\nabla H(y))\cdot v=0$. Moving $z$ instead gives the same at the other endpoint. Conversely equal first jets give equal heights and hence zero gain.

**PROVED ON PAPER.** Assume each chart is locally strongly convex in the height, and no first-jet fibre contains a proper modular progression. For each compact $K$ in the open support there is a constant $c_K>0$ such that every modular row in $K$ satisfies
\[
 F(H(x))+F(H(z))-2F(H(y))
       \ \ge\ c_K\,\lVert x-z\rVert_{\mathrm{physical}}^2 .
\]
Here the chord uses the ordinary representatives, as in the integer transfer. Cover $K$ by finitely many sufficiently small open balls whose doubled-radius balls lie in charts and have positive convexity moduli. For representatives $x,z\in K$ sufficiently close, a doubled-radius ball contains their segment. Put $m=(x+z)/2$ in that ball. The modular rows $(m,y,m)$ and $(y,m,y)$ show $H(m)=H(y)$ since $2m=2y$. Local strong convexity of $H$ and the displayed scalar inequality now give a uniform squared-chord lower bound. For the remaining rows, the modular relation is closed on $K^3$, the physical chord is bounded away from zero, and the continuous gain is strictly positive. The minimum of gain divided by squared chord is positive on that compact set whenever it is nonempty. Rescale $F\circ H$ by $1/c_K$. If the support is a finite union of convex pieces with boundaries included, discard their boundaries and exhaust their open interiors by compact sets, losing arbitrarily little volume. Constants can depend on the compact restriction.

## The two formulae in the ridge construction

**PROVED ON PAPER.** On an old chart with fold label $s\in\{0,1/2\}$, write
\[
 H_\mathrm{old}(p)=U(p_1+p_2)^2+6(p_1-s)^2,\qquad U=24/e^2>0.
\]
The second gradient coordinate gives $2U(p_1+p_2)$, and the difference of the two gradient coordinates is $12(p_1-s)$. Equal gradients force the same ordinary level and folded abscissa. The physical points therefore differ by $(s-s',s'-s)$, which the doubling map kills. The two linearly independent squares also give strong convexity. On the unit square with the stated folds, $0\le H_\mathrm{old}\le M=96/e^2+2$. [Old height](ParametricSlantOld.lean) · [Fold definitions](RefinedOldHeight.lean)

For every new tag $(i,j)$ write $w=2p-(i,j)$, $a=1-w_1$, $n=w_1+w_2-(2-L)$. The common formula is
\[
 G(w)=A+D(C-a)\!\left(\frac{n}{C-a}\right)^k+
             \tfrac12\lVert w\rVert^2 ,
 \qquad A=2M+3,\quad D\ge0 .
\]
On the common convex domain $n>0$, $C-a>0$, the perspective term is convex. Indeed $u\mapsto u^k$ is convex for $u>0$ and every integer $k\ge0$, including the constant and linear cases. Its perspective is convex and its arguments are affine in $w$. Monotonicity of its gradient gives
\[
 (\nabla G(w)-\nabla G(w'))\cdot(w-w')\ge\lVert w-w'\rVert^2.
\]
All new tags have physical gradient $2\nabla G(w)$. Equal gradients give the same $w$ and therefore the same doubled torus point. The bound $G\ge A>M$ separates old from new heights. In each class all points of one first-jet fibre have a common double. If $x+z=2y$ and $2x=2y$, cancellation gives $x=z$. The compact theorem applies to both formulae together. An enlarged support must retain the stated physical folds and new formula domain and obey weak Jensen on every occupied row. [Two height classes and their scales](RidgeTile.lean) · [Perspective](CriticalCutRank.lean) · [Energy](RefinedTileHeight.lean)

## A restriction that survives even when first jets repeat

**PROVED ON PAPER.** Let $E$ be a positive-measure subset of a compact torus, with a measurable bounded weak midpoint height $H$ whose essential highest level has zero Haar measure. There exists $y$ in the essential closure of $E$ satisfying
\[
                \mu(E\cap(2y-E))=0 .
\]
Write $M=\operatorname{ess\,sup}_E H$ and choose $y_j$ in the essential closure of $E$, in $E$, with $H(y_j)>M-1/j$. Whenever $x,2y_j-x$ belong to $E$, except on a null set both have height at most $M$. Weak Jensen then gives $H(x)>M-2/j$. The length of this highest band tends to zero by the hypothesis at $M$. Take a convergent subsequence of $y_j$ and apply continuity of the convolution $\mathbf1_E*\mathbf1_E$, which follows from continuity of translations in $L^1$.

On a primitive circle direction, restricting a piecewise strongly convex height to each line segment gives a strictly convex real function. Each level occurs at at most two points of each segment, so the preceding conclusion holds on measurable positive-length sections inside chart interiors. Finitely many physical patches and the seam of an integer-direction circle give finitely many segments when the patches are convex. It follows that $|E|\le1/2$, and for any containing footprint $F$,
\[
 |F\setminus E|\ \ge\ \tfrac12\min_t |F\cap(t-F)|.
\]
At the reflection with zero overlap, each paired point of $F$ or its partner must belong to the deleted set, up to null sets. Thus constraints using only this slice inequality survive the weaker height assumption. [Earlier reflection theorem for strict admissibility](Circle-reflection-obstruction.md)

**PROVED ON PAPER.** The first-jet hypothesis has content. Take the circle set $E=\{x:3x\bmod 1\in(0,1/2)\}$ and $H(x)=(3x\bmod1)^2$ there. Each chart is strongly convex. For an occupied modular row the three images under multiplication by $3$ lie in the same open half-interval and satisfy an ordinary midpoint equation there, hence weak Jensen holds. Each full orbit $x,x+1/3,x+2/3$ has identical heights and gradients. A height that is strict on every proper row cannot keep all three points of any such orbit, since adding its three strict midpoint inequalities is impossible. By Haar invariance it must lose at least one third of this support. This example also shows why a circle classification using the absence of finite strict cycles cannot simply be transferred.

**LEAN-CHECKED.** The companion module verifies directional differentiation at a tied local minimum, the scalar gain bound, the strictness test on three heights, recovery of both old coordinates, gradient injectivity after adding the identity-gradient energy, and cancellation in the doubling fibre. The continuum compactness, perspective argument, reflection argument and applications above are proved on paper. [Lean module](WeakRidgeStrictification.lean) · [Compiler transcript](../work/phase34_weak_ridge_lean.log)

## An exact gate for arbitrary quadratic chart searches

**PROVED ON PAPER.** For chart $i$ let $U_i$ denote its open physical domain, with
\[
 H_i(p)=c_i+(p-b_i)^\mathsf{T} Q_i(p-b_i),\qquad Q_i=Q_i^\mathsf{T}>0 .
\]
Here centres $b_i$ are ordinary vectors, with no requirement that a centre lie in its chart. At an ambient gradient $g$, the unique physical point is $b_i+\frac12Q_i^{-1}g$, and its value is $c_i+\frac14g^\mathsf{T}Q_i^{-1}g$. For two different pairs $(Q_i,c_i)$ these values coincide only on the zero set of a nonzero polynomial in $g$. Such a set is Lebesgue null, as is its inverse image under the invertible affine gradient map of either chart. Delete all these finitely many null loci. For a remaining tied row the three charts must have the same pair $(Q,c)$. At a common gradient their three physical points are $b_i+v,b_j+v,b_k+v$ at exactly the same offset $v$.

Consequently the following finite test detects every remaining obstruction to the scalar change of height. In each common $(Q,c)$ group inspect triples of chart centres with $b_i+b_k-2b_j\in\mathbb Z^d$ and $b_i-b_k\notin\mathbb Z^d$. Keep a triple precisely when the intersection of the open offset domains $U_i-b_i,U_j-b_j,U_k-b_k$ is nonempty. Every kept triple supplies an open set of equal-jet progressions. If none is kept, every compact subset of the remaining full-measure support recovers the squared chord bound as above. In using the near-endpoint part, the arithmetic midpoint can lie on a deleted null locus: the *original* weak inequality and original local convex height still apply there. Thus, even for arbitrary independently chosen positive-definite quadratic forms, a weak-only area advantage requires an overlapping proper triple of translated copies of the same normalized quadratic. This implication is one-way. A single equal-height progression can admit another height that distinguishes its sites.

**PROVED ON PAPER.** One can sometimes retain the original domains despite surviving triples. Introduce a real number $d_i$ per chart. For every kept triple impose $d_i+d_k-2d_j\ge1$. For each pair of charts with the same $(Q,c)$, doubled centres equal modulo $\mathbb Z^d$, and overlapping open offset domains, impose $d_i=d_j$. These are exactly the repeated-endpoint ties on the part remaining after null deletion. If this finite linear system is feasible, the full-measure compact restriction again supports a squared-chord height.

To see this, take a compact $K$ in the interiors of the surviving chart pieces, avoiding the null loci. The finitely many pieces of $K$ are individually compact because the interiors form a disjoint open cover of $K$. On chart $i$ use $F(H)+\delta d_i$ with $\delta>0$. A chart triple with *negative* correction has no original zero-gain row on $K$: proper zero rows received a positive correction, and repeated-endpoint rows received zero correction. Its original transformed gain therefore has a positive minimum whenever the class contains a row. Take $\delta$ small enough to preserve half that minimum in all such classes. Classes with positive correction have a uniform positive lower bound. For a zero-correction class there is no proper zero row, and the original local convexity argument provides a uniform squared-chord bound near coincident endpoints. On its remaining compact rows there is a positive minimum of gain divided by squared chord. Adding one common constant restores nonnegativity of the resulting height if needed. In particular, fixed-chart searches with rational centres and polytopes can test a finite linear system before attempting a continuum record.

**PROVED ON PAPER.** The offset test needs no numerical optimizer. Merge chart indices tied by the repeated-endpoint equations. On the remaining classes, repeatedly remove all classes which are not the middle of any proper row having both endpoints still present. If a nonempty set remains with no class removable, a class with highest offset there contradicts its own midpoint inequality. If all classes are removed, set the offset of a removed class to $3^r$, where $r$ is the number of classes present at the start of its removal round. When the middle of a row is removed at least one endpoint has already been removed in an earlier round. Its offset already exceeds twice the offset of the middle. Thus these integer labels satisfy every inequality.

**COMPUTED.** The companion program accepts rational convex polygons and rational quadratic coefficients. It finds the open intersections by exact half-plane intersection, reports every simultaneous triple and checks either explicit integer offsets or the failure of the removal test. Five test cases use the circle cover in one coordinate with a half-interval in the other. The full two-fold cover has no proper tied triple and admits offsets. The full three-fold cover has three proper tied triples and fails. Keeping the first three sheets of a six-fold cover has a proper tied triple, but offsets $(27,3,27)$ repair it. The first four sheets of a five-fold cover have four proper tied triples and fail. The three sheets indexed by $0,1,3$ of a seven-fold cover have no proper tied triple. Each cover in these examples inherits weak Jensen from a square of side $1/2$. The program tests jets and offsets only; weak Jensen for a separately supplied input needs its own proof. [Exact checker](../work/phase34_weak_ridge_germs.py) · [Transcript](../work/phase34_weak_ridge_germs.log)

## A sharp density ceiling for translated copies of one window

**PROVED ON PAPER.** In $\mathbb T^d$ take a family of occupied sets $b_i+W\bmod\mathbb Z^d$ with the **same measurable window** $W\subset\mathbb R^d$, and let
\[
                      H(b_i+u)=f(u)+c_i\qquad(u\in W).
\]
Assume $f$ is strictly convex on a convex domain containing $W$, and $H$ obeys weak Jensen on every occupied modular row. The constants $c_i$ are arbitrary. Keep one representative of each centre modulo the lattice: repeated centre labels with the same window occupy the identical set, and a single-valued height forces their constants to agree whenever $W$ is nonempty. If the doubled-window images overlap, the collision is of measure zero. Consequently
\[
       |\text{occupied set}|\ \le\ \sum_i |W|\ \le\ 2^{-d}.
\]
For open $W$ the doubled windows have disjoint interiors, with no self-overlap under lattice translation. In the plane this gives the sharp ceiling $1/4$ even with arbitrary centre locations, window shapes and chart constants.

For a collision, take two indices and a lattice translate such that $b_i+2u=b_j+2w$ modulo the lattice, with $u,w\in W$. The following two rows hold modulo the lattice:
\[
  (b_i+u)+(b_j+u)=2(b_j+w),\qquad
  (b_i+w)+(b_j+w)=2(b_i+u).
\]
Together they give $f(w)-f(u)=(c_i-c_j)/2$. For the fixed indices and lattice translate, $w-u=v$ is fixed. If $v=0$, the two centres coincide modulo the lattice and the fixed equality is the diagonal copy. Otherwise the constant finite-difference locus has Lebesgue measure zero. Indeed, on every line parallel to $v$, parameterize so that $v$ corresponds to a positive increment $h$. For the strictly convex restriction $g$, the difference $g(s+h)-g(s)$ is strictly increasing where both arguments are in its domain. For $s<t$, apply strict convexity to the two interior points $s+h,t$ of $[s,t+h]$ and add their bounds to get $g(s+h)+g(t)<g(s)+g(t+h)$. Thus each parallel line meets the constant-difference locus in at most one point; Fubini gives the conclusion, using the measurability of the window overlap. For open windows any nonempty such overlap is open and has positive volume, so it is impossible. This reasoning includes $i=j$ with a nonzero lattice translate and hence also excludes self-overlap almost everywhere. The countably many lattice choices give disjoint periodized sets up to null sets. Their total volume is $\sum_i 2^d|W|$, bounded by the normalized torus volume $1$.

**PROVED ON PAPER.** The open box $W=(0,1/2)^d$ at a single centre attains $2^{-d}$, with squared Euclidean norm as its height. For a many-chart extremizer, take any positive integer $q$, $W=(0,1/(2q))^d$ and all $q^d$ centres in $(\frac1q\mathbb Z/\mathbb Z)^d$. The height $f(u)=q^2\lVert u\rVert^2$ is the pullback of the box height by multiplication by $q$; all rows in the smaller box are ordinary midpoint rows. This support has the same volume $2^{-d}$. In particular the ceiling is attained even with full order-three cycles when $3\mid q$. A proposal using dissimilar windows or a height with different offset dependence between charts falls outside this packing argument.

**PROVED ON PAPER.** If chart $i$ uses its own measurable offset window $W_i$ but retains $H(b_i+u)=f(u)+c_i$ on a common convex function domain, take the shared core $W_0=\bigcap_i W_i$. The preceding proof applies unchanged to the core on every distinct centre, even when $W_0$ is nonconvex. The rest of the union costs at most the sum of its chart volumes:
\[
          |\text{occupied set}|
          \ \le\ 2^{-d}+\sum_i |W_i\setminus W_0|.
\]
In particular a planar support beating $0.2971349053952$ must have $\sum_i|W_i\setminus W_0|>0.0471349053952$. This is aggregate off-core area; it counts a difference in multiple charts as many times as it occurs. More generally every nonempty subset $I$ of distinct centres satisfies $|I|\,|\bigcap_{i\in I}W_i|\le 2^{-d}$. [Rational lower bound for the certified ridge area](Retuned-ridge-and-reciprocal-sector-certificate.md)
