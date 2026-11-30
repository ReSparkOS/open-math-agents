# Asymmetric windows with a common convex height profile

**PROVED ON PAPER.** Let finitely many charts in $\mathbb T^d$ have the form $b_i+W_i\bmod\mathbb Z^d$, with $W_i$ arbitrary measurable subsets of a common convex domain in $\mathbb R^d$. On chart $i$ use the height $H(b_i+u)=f(u)+c_i$ for a common strictly convex $f$ and arbitrary constants $c_i$. Assume the height is single valued and obeys weak Jensen on all occupied modular rows, including coincident endpoints. Assume the centre labels are distinct modulo the lattice. All volumes below are Lebesgue volumes, with unit total Haar measure on the torus.

## An exact occupancy formula

Group centres into classes $J$ by the pair $(2b_i\bmod\mathbb Z^d,c_i)$. Set $V_J=\bigcup_{i\in J}W_i$ and let $S$ be the occupied torus support. Then
\[
 |2S|=2^d\sum_J|V_J|,\qquad
 |S|=2^{-d}|2S|+\sum_J\left(\sum_{i\in J}|W_i|-|V_J|\right).
\]
In particular if all doubled centres are distinct then $|S|\le2^{-d}$, regardless of the shapes. Even a full order-three cycle of centres cannot take this construction past $1/4$ in the plane.

For the proof, two occupied sites with the same double have the same height, by the two weak repeated-endpoint rows. Holding fixed the centre indices and lattice difference, coincidence of doubled images gives $w=u+v$ for a fixed $v$. The height tie gives $f(u+v)-f(u)=c_i-c_j$. If $v\ne0$ its solution set has measure zero. On each parallel line $g(s+h)-g(s)$ is strictly increasing for strictly convex $g$ and $h>0$: add the strict chord inequalities for $s+h,t$ in $[s,t+h]$ to compare $s<t$. Now apply Fubini to the measurable overlap. For $v=0$ one needs both the same doubled centre and the same constant. The countably many comparisons show that each map $u\mapsto 2b_i+2u$ is injective almost everywhere on its class union, and that distinct classes have disjoint images up to null sets. The same argument applied to coincidence before doubling gives disjoint physical chart images almost everywhere, since distinct centres cannot then have $v=0$. This proves both identities.

**PROVED ON PAPER.** The upper bound $1/4$ when doubled centres are distinct is sharp even for three nonempty and unequal windows. Partition the physical half square $(0,1/2)^2$ along vertical cuts at $1/8$ and $1/3$, assigning the left, middle and right pieces respectively to centres $(2/3,0),(1/3,0),(0,0)$. Let $W_i$ be each assigned piece minus its centre. With $f(u)=\lVert u\rVert^2$, and the three constants respectively $-5/36,1/9,0$, the resulting height is the maximum of these three translated quadratics on the square. Subtracting $\lVert p\rVert^2$ leaves the maximum of three affine functions, so the height is strongly convex. Every modular row in the half square is ordinary. The doubled centres are all different and the windows have three different widths. A common additive constant can make all heights nonnegative.

## Which three-centre configurations could use a weak height?

**PROVED ON PAPER.** For at most three centres with a common positive-definite quadratic $f$ and open chart windows, any support of measure greater than $2^{-d}$ yields an ordinary squared-chord construction on compact subsets of arbitrarily close measure. Thus a construction beyond the planar benchmark that gains specifically from equalities in the weak height needs at least **four** such centres. This theorem leaves possible improvements under ordinary admissibility with two or three centres open.

By the occupancy formula there must be a half-period pair $b,b'$ with $2b=2b'$ and equal constants. For a first-jet tie, equality of the two gradients forces identical offsets because the quadratic has invertible Hessian. A proper modular equal-jet progression of centres must use three distinct centres. If all share a double then the modular relation forces its endpoints equal. With a pair and a singleton, the singleton must be its middle: if $b'+c=2b$, then $c=b'$ since $2b=2b'$. Assign offset $1$ to both members of the half-period pair and $0$ to the singleton. Every proper simultaneous tie gains 2, and every repeated-endpoint tie is respected. A sufficiently small multiple of these offsets added to the strictly increasing scalar change $H\mapsto H+H^2$ after shifting $H\ge0$ recovers a squared physical chord on every compact interior restriction. The compactness and near-coincident endpoint arguments are in the first-jet theorem. For a single half-period pair plus a singleton the occupancy identity also requires common area of the paired offset windows at least $|S|-2^{-d}$. [First-jet theorem and finite offset criterion](When-weak-ridge-heights-recover-the-full-chord.md)

## A sharp corner condition for two diagonal half squares

**PROVED ON PAPER.** Normalize the two diagonal charts to physical points $(q+i(1,1))/2$, with $q\in B=(0,1)^2$, $i\in\{0,1\}$, and occupied offset sets $U_i\subset B$. Suppose both charts use one strictly convex profile $f(q)$ continuous on $[0,1]^2$. If the essential closure of $U_0\cup U_1$ contains any corner where $f$ is maximal on the closed square, then
\[
                     |U_0|+|U_1|\le1 .
\]
The physical area is therefore at most $1/4$. This includes arbitrary deletions that retain points arbitrarily close in measure to a highest corner. It applies to unequal chart constants as well: a strict improvement over $1/4$ would require a positive-measure common offset by the occupancy formula, forcing the constants equal.

Take occupied points $m_j$ approaching that corner $c$. For any $q\in U_1$, set $p_j(q)=1-q+2(m_j-c)$ coordinatewise, eventually in $B$. Whenever $p_j(q)\in U_0$, the physical endpoints with tags $0,1$ and midpoint above $m_j$ form a modular row. Strict convexity and the interior positions give $f(1-q)+f(q)<2f(c)$. Continuity thus excludes $p_j(q)\in U_0$ for all sufficiently large $j$. Dominated convergence, followed by continuity of translations of $\mathbf1_{U_0}$ in $L^1(\mathbb R^2)$, gives $|U_1\cap(1-U_0)|=0$, proving the assertion. In particular, with $U_0=B$, no positive-area addition in its diagonally opposite half square is possible. Horizontally or vertically adjacent charts over a single half square already obey $1/4$ by the primitive-circle section bound.

**COMPUTED.** Exhaustive tests on full open cells of the two diagonal squares give maximum physical area $1/4$ at each square subdivision $m=2,3,4$, for each of three quadratic profiles: isotropic centred at $(1/2,1/2)$, weights $(1,4)$ centred at $(-1,0)$, and isotropic centred at $(-3,-1)$. Membership in the two sheets is optimized separately. These are continuum-safe cell masks and exact finite optima. For the two-diagonal-sheet class with arbitrary windows avoiding all highest corners, a continuum optimum is still open here.

To verify the finite reductions, in one normalized coordinate let the endpoint offsets be $p,q$ and the middle $r=(p+q+\sigma)/2\in(0,1)$ with $\sigma=\pm1$. The gap for a quadratic centred at $c$ is
\[
 \tfrac12(p-q)^2-\sigma(p+q-2c)-\tfrac12 .
\]
For fixed $s=p+q$ the nearest feasible $p-q$ to zero is its projection onto the interval imposed by the two endpoint cells. Its square times $1/2$ has slope of magnitude at most $1$, since $|p-q|\le1$. The infimum therefore occurs at the largest $s$ for $\sigma=1$ and smallest $s$ for $\sigma=-1$. Coordinate infima add, with the requested quadratic weights. A negative infimum forbids the corresponding set of two or three tag-cell choices. The exhaustive referee fixes the larger sheet first, removes all forbidden members of the second sheet, and checks the graph of remaining forbidden pairs by exact branching. The full first square attains the bound. The same referee enumerates all triples of centres through several finite tori to check the half-period classification. [Continuum cell tests](../work/phase35_asymmetric_cells.py) · [Exact enumeration](../work/phase35_asymmetric_referee.py) · [Transcript](../work/phase35_asymmetric_referee.log)
