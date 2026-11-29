# Classification at half-density for finite unions of circle arcs

**PROVED ON PAPER.** Let \(E\) be a measurable subset of the circle \(\mathbb T=\mathbb R/\mathbb Z\), of normalized length \(1/2\), that agrees up to a null set with a finite union of arcs. Suppose it has a real height satisfying

\[
h(x)+h(z)\ge 2h(y) \quad (x+z=2y)
\]

for \(x,y,z\in E\), with strict inequality whenever \(x\ne z\). Up to a null set, a rotation and a reflection, \(E\) is a semicircle or

\[
E_b=(0,b)\ \cup\ (1/2,1-b),\qquad 0<b<1/2 .
\]

Conversely each displayed open-arc representative admits the explicit height below. The necessity assertion permits arbitrary null modifications to the footprint; the converse establishes existence of a representative, since adding specially chosen null sets can destroy admissibility. This classification uses no boundedness or measurability of the originally supplied height.

**LEAN-CHECKED.** For the canonical two-arc representative, $H(x)=8(1/2-\alpha_x)^2$ lies between $0$ and $2$ and satisfies
$$
H(x)+H(z)-2H(y)\ \geq\ (x-z)^2
$$
for every modular midpoint triple, using the ordinary representatives in $[0,1)$. This is the one-dimensional squared-distance inequality used in the planar construction. For $x=j/m$ the scaled height $m^2H(x)$ is an integer at most $2m^2$, giving cap exponent $2$. The Lean statements quantify over both possible arcs for each of the three points and every integral carry. The classification of the shapes is proved on paper below. [Lean theorem and cap](TwoArcHeight.lean) · [Published squared-distance inequality](https://arxiv.org/html/2406.12290v1#S4)

## Explicit grid obstruction for three or more arcs

**PROVED ON PAPER.** First suppose \(U\) is a union of exactly \(N/2\) of the \(N\) equal cells, where \(N\) is even. With \(k\) occupied cyclic runs, define the integers

\[
c_r=N\,|U\cap(r/N-U)|.
\]

If \(c_r=0\), reflection in \(r/(2N)\) takes the occupied cells to their complement, and \(c_{r+1}=c_{r-1}=k\). Shifting a complement by one cell uncovers exactly one occupied cell per run. If \(c_r>0\), then \(c_r\ge1\).

Take the centers of the \(4N\) refined cells, at \(p_j=(j+1/2)/(4N)\). The exact number of sampled \(x\) such that \(x,2p_j-x\in U\) equals \(3c_r+c_{r+1}\) or \(c_r+3c_{r+1}\) for \(r=\lfloor j/2\rfloor\) reduced modulo \(N\). Indeed \(2p_j\) lies one quarter or three quarters of the way between \(r/N\) and \((r+1)/N\). The reflected overlap is affine between successive coarse knots, since all arc endpoints are coarse grid points. Its value at \(2p_j\) multiplied by \(4N\) counts the refined midpoint sites exactly, each reflected intersection being a union of refined cells.

If both coarse counts are positive, this gives at least four endpoint choices. If one vanishes, it gives at least \(k\). For \(k\ge3\) there are thus at least three endpoint choices for every sampled center. At most two are fixed under reflection. Every occupied center belongs to a strict midpoint triple with both endpoints in this same finite set. A point of maximal height on the set contradicts its midpoint inequality.

**PROVED ON PAPER.** For real endpoints choose arbitrarily large even \(N\) with every endpoint within \(1/(16kN)\) of a coarse boundary. Simultaneous Dirichlet approximation applied to twice all the endpoints supplies such \(N=2n\); an exact simultaneous denominator can be replaced by its multiples. Choose \(N\) so large that rounding endpoints to the nearest coarse boundary preserves their cyclic order. The rounded total length times \(N\) differs from \(N/2\) by at most \(2k/(16k)<1\), so the rounded set has exactly half the cells occupied. Each refined site is at least \(1/(8N)\) from every coarse boundary, hence its membership agrees with the original arc pattern. A small common translation preserves these incidences and can avoid sampling the exceptional null set at any site. The forbidden pattern persists on the translated grid. Thus \(k\le2\).

## Identifying the two-arc shape

**PROVED ON PAPER.** By [the measurable reflection theorem](Circle-reflection-obstruction.md), after a rotation one has \(E^c=-E\) up to a null set. Reflection exchanges the interiors of the maximal component arcs and the gap arcs. Its fixed points \(0\) and \(1/2\) must therefore be boundary points. With two component arcs the two remaining endpoints are \(b,-b\), \(0<b<1/2\); reflection cannot fix either. Alternating membership around these four endpoints gives \(E_b\) up to an optional reflection. The one-arc case is a semicircle by its length.

**PROVED ON PAPER.** A second direct rational-cell test covers all two-run cell sets: if one of the \(c_r\) vanishes, the reflection and fixed-point argument gives exactly the canonical two-arc shape. If every \(c_r>0\), the same refined grid has at least four endpoint choices for every center and is itself a forbidden core.

## Heights and quantitative gap

**PROVED ON PAPER.** There is also a positive deletion bound for rational footprints. Let $U$ be a half-length union of cells of the $N$-grid outside the classified shapes. For every admissible measurable set $S$ on the circle,
$$
|U\setminus S|\ \geq\ \frac{1}{4N}.
$$
All $4N$-grids of the form $\alpha+\mathbb Z/(4N)$, $0<\alpha<1/(4N)$, meet exactly the same coarse cells at the same indices. Their occupied $U$-indices form the finite obstruction proved above, independent of $\alpha$. At least one of these indices must be missing from $S$ on each grid. Integrating that integer count over $\alpha$ gives the displayed lower bound. Points of $S$ outside $U$ may be arbitrary. If the endpoints move by at most $\Delta<1/(8N)$, the phases $\Delta<\alpha<1/(4N)-\Delta$ still realize the same obstruction and the resulting lower bound is $1/(4N)-2\Delta$.

**PROVED ON PAPER.** For \(x\in E_b\) let \(\alpha_x=x\bmod(1/2)\in[0,1/2)\) and put \(h(x)=(1/2-\alpha_x)^2\). Call a point's tag zero on its first arc and one on its second. For two endpoints of the same tag, \(2\alpha_y=\alpha_x+\alpha_z\) at every allowable midpoint \(y\), since both sides represent the doubled physical midpoint modulo 1. Then

\[
h(x)+h(z)-2h(y)=\tfrac12(\alpha_x-\alpha_z)^2 .
\]

This is strictly positive for distinct endpoints of the same tag. It is zero for identical endpoints, including any midpoint differing from them by \(1/2\). For endpoints of different tags, \(\alpha_x+\alpha_z<b+(1/2-b)=1/2\), so \(\alpha_y=(\alpha_x+\alpha_z)/2+1/4\). With \(m=(\alpha_x+\alpha_z)/2<1/4\),

\[
h(x)+h(z)-2h(y)
=\tfrac12(\alpha_x-\alpha_z)^2+3/8-m
>\tfrac12(\alpha_x-\alpha_z)^2+1/8 .
\]

Thus every canonical set has an admissible representative and every nontrivial row is strict. For a one-arc open semicircle, rotate it to \((0,1/2)\) and use the same-tag calculation.

**PROVED ON PAPER.** On a grid of denominator \(m\), the integer height \(4m^2h(x)\) has cap at most \(m^2\) and the same signs for every row. The continuous gap is also at least \(\tfrac12 d_{\mathbb T}(x,z)^2\). In the same-tag case the two circular and folded distances agree, and in the different-tag case the circular distance is at most \(1/2\). This is the standard one-dimensional quadratic cap scale, with no improvement in the half-density bound.

**COMPUTED.** The [standalone direct checker](../work/phase3_patch_halfcircle_referee.py) exhausts **every** half-density word for \(N=4,6,\ldots,18\). It uses direct modular reflections on \(4N\) sites for each rejected footprint, and checks the integer quadratic height on every row of each accepted footprint. Across these sizes it verifies 548 heights and 65,646 full-grid obstructions. To reproduce the totals run

~~~sh
python work/phase3_patch_halfcircle_referee.py
~~~

**PROVED ON PAPER.** For the narrower antipodal-selector class the same argument already works on a \(2N\) grid, as at most one fixed endpoint can be occupied. The classification reduces to the semicircle since both tags coexist on an interval for all \(0<b<1/2\). As a consequence even nonconvex, disconnected polygonal exchanges of the \(00,10\)-for-\(11\) type inside \(a+b<1/6\) fail. [Selector proof and planar application](Planar-paired-exchange.md)
