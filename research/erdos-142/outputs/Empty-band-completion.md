# The empty quarter-band stays empty when the limiting published footprint is kept

**PROVED ON PAPER + COMPUTED.** Let \(T\) be the open polygon interiors of the limiting EHPS footprint (\(\varepsilon=0\)). Let \(S\) be any measurable subset of the two-torus admitting a real height with nonnegative midpoint gain and strict gain for distinct endpoints. If \(S\) contains \(T\) up to a null set, then

\[
\big|S\cap\{(x,y):5/12<(x+y\bmod1)<2/3\}\big|=0.
\]

The height of \(S\) can vary everywhere. This settles the residual corner of the [earlier empty-band calculation](Empty-diagonal-band.md). Other diagonal bands and constructions that discard some of the limiting footprint remain open. This theorem makes no assumption about attainment of a bounded quantitative height on the limiting polygons.

**PROVED ON PAPER + COMPUTED, reduction to a corner.** The vertical sections of \(T\) have length \(1/2\) for \(1/2<x<11/12\), and its horizontal sections have length \(1/2\) for \(1/6<y<5/12\). The circle bound excludes positive-area additions on those strips. On the rest use all translates of \((\mathbb Z/36)^2\). In each mesh square, write the fractional phase as \((r,t)\). The polygon boundaries and the strips change membership only at the phase-square edges and at \(r+t=1,\ 2r+t=1,2\). The four remaining open triangles are represented by \((1,2),(3,2),(3,4),(5,4)\) divided by 6.

For each of the 432 candidate triangles outside the saturated strips, the checker inserts a single point into the entire sampled \(T\). Of the 432, exactly 430 give a forbidden finite core. Every occupied doubling class in such a core is the midpoint of two distinct core sites, so a class of maximal height cannot satisfy its row. The two remaining triangles form precisely the corner

\[
p=(1/2-u,\,1/6-v),\qquad u,v>0,\quad s=u+v<1/36.
\]

**PROVED ON PAPER, uniform core in the residual corner.** Use the affine circle \(t\mapsto p+t(2,-3)\pmod1\). Distinct parameters give distinct points since the direction is primitive. Its points are in \(T\) throughout the following parameter intervals:

| Interval of \(t\) | Published polygon |
|---|---|
| \(1/4-s<t<1/4+u/2\) | Second |
| \(2/5\le t<1/2-s\) | Third |
| \(1/2+u/2<t\le71/100\) | First |

For the first interval use representatives \(x=1/2-u+2t,\ y=7/6-v-3t\). For the other two use \(x=-1/2-u+2t,\ y=13/6-v-3t\). Substitution in the polygon inequalities proves the table. Every inequality is affine in \((u,v,t)\) on its indicated prism. The standalone certificate verifies the inequalities at its six vertices and checks strictness in its interior, including on the fixed outer faces \(t=2/5,71/100\).

Choose a large multiple \(q\) of 100 with \(1/q<\min(s/4,1/400)\). Pick \(h\in q^{-1}\mathbb Z\) strictly between \(1/4-s\) and \(1/4-s/2\). Use the following finite set of parameters:

\[
\{0,h\}\ \cup\ \left(q^{-1}\mathbb Z\ \cap\
\left([2/5,71/100]\setminus[1/2-s,1/2+u/2]\right)\right).
\]

By the table, every listed parameter apart from zero maps to \(T\). If \(p\) is admitted, every listed point belongs to the proposed footprint. Each has a strict midpoint row:

| Middle | Distinct endpoints (parameters modulo 1) |
|---|---|
| \(0\) | \(45/100,\ 55/100\) |
| \(h\) | \(0,\ 2h\) |
| \(2/5\) | \(h,\ 4/5-h\) |
| \(71/100\) | \(0,\ 42/100\) |
| Other long-interval site \(t\) with both neighbors retained | \(t-1/q,\ t+1/q\) |
| Other long-interval site \(t\) incident to the gap | \(t-1/20,\ t+1/20\) |

For the last row, the gap has length \(s+u/2<1/24\). The missing immediate neighbor puts \(t\) within \(1/q\) of the gap. Since \(1/24+1/q<1/20\), the displayed endpoints are strictly to either side of it and still in \([2/5,71/100]\). For the \(h\) row, \(1/2-2s<2h<1/2-s\), inside the lower long interval. All other endpoint inclusions follow from \(0<s<1/36\). A point of maximal height now contradicts its own strict row.

**PROVED ON PAPER, null changes.** Put \(N=T\setminus S\). Every compulsory old point is \(p\) plus a rational torus shift, both in the order-36 reduction and in the adaptive-order proof. If \(|N|=0\), almost every \(p\) avoids all rational translates of \(N\) at once. Hence the same contradictions apply even when the required grid order depends on \(p\), proving the area statement.

**COMPUTED.** The [standalone referee](../work/phase6_empty_band_completion.py) checks the order-36 reduction with direct endpoint-pair masks and the three rational prisms. It also constructs four examples of the adjustable core and checks every row and the original polygon membership of every compulsory site. The uniform argument above covers every residual parameter. Run

~~~sh
python work/phase6_empty_band_completion.py
~~~
