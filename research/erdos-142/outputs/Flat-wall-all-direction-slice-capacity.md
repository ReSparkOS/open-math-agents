# The exact capacity of all rational-direction slice tests on the flat tile

**PROVED ON PAPER and COMPUTED.** Fix the old polygons and both odd sheets of the flat tile. Retain its original zero sheet and allow additions within the same underlying strip. After the 384-grid exclusions, imposing the half-circle bound on sections in **every primitive rational direction** gives the exact relaxed area

\[
\frac{997249606527249401413379}{3339816000000000000000000}
=0.2985941760046809\ldots .
\]

The horizontal sections alone attain this bound in the relaxation. Every other rational-direction inequality already holds for the larger raw envelope, before any exclusion. This computation gives an upper bound for admissible completions in this class. Realizing the relaxed area with one admissible height remains open.

## Why the circle theorem applies

Take a primitive integer normal \((u,v)\). The fibre of \(ux+vy=s\pmod1\) is a translate of the image of \(t\mapsto(vt,-ut)\) on the circle. Primitivity makes this map injective, and it carries circle Haar measure to conditional Haar measure. The parameter map preserves midpoint equations. If two parameters differ, their physical representatives differ in at least one coordinate, so the planar positive squared chord gives strict midpoint gain. Equal endpoints still give the weak midpoint inequality. Restricting the height therefore gives the hypotheses of the Lean-checked theorem `CircleHeightOptimum.circle_upper`. Completed-measurable sections can use its completed version for almost every fibre.

## Why all the other directions have spare capacity

Write the raw envelope as the three old convex polygons and four trapezoids for each of the three allowed lifts of the underlying strip. Their interiors are disjoint. Let \(A\) be their total area, and \(W_x,W_y\) the sums of their individual projection lengths. Exact polygon arithmetic gives

\[
A=\frac{13087574170773812540401}{40401000000000000000000},\quad
W_x=\frac{937499999}{500000000},\quad
W_y=\frac{11124999973}{3000000000}.
\]

When \(v\ne0\), fixing a horizontal coordinate on the fibre leaves \(|v|\) equally spaced vertical coordinates. For any interval the fraction of these points it contains is at most the interval length plus \(1/|v|\). Each polygon cuts a vertical line in an interval. Integrating over its horizontal projection and summing bounds the total conditional mass by \(A+W_x/|v|\). Exchanging the axes gives \(A+W_y/|u|\) when \(u\ne0\). These bounds are strictly below one half for \(|v|\ge11\) or \(|u|\ge22\), respectively.

**COMPUTED.** Choose the sign so \(u>0\) for nonhorizontal fibres. Just 267 primitive normals remain. For each one, the verifier triangulates each polygon. If the three projected vertex levels are \(l\le m\le r\), the projected mass density is piecewise linear, rising to \(2|\triangle|/(r-l)\) at \(m\) and falling back to zero. This follows by taking parallel slices of a triangle. A zero-length side in the projected interval introduces a jump. The verifier folds these linear segments modulo one and checks both one-sided extrema on every interval. As a second check, it intersects the actual lines at level \(1/103\) with every polygon in all 267 directions and checks the integrated mass in every direction.

Only normals \((1,0)\) and \((1,1)\) reach one half, and the next highest essential supremum is \(499999999/1000000000\). Boundary lines do not affect the integral. The open raw footprint also obeys the same upper bound on every fibre, since its section length is lower semicontinuous under translations.

## Exact horizontal cost, with attainment in the relaxation

Let \(E\) denote the raw footprint with the certified rectangles and the two earlier exclusions removed. Its area is \(96915414702307712621203/323208000000000000000000\). Write \(e(y)=|E_y|\). Its excess over \(1/2\) is positive exactly on these two open intervals, up to endpoints,

\[
\left(\frac{312500003}{1500000000},\frac{2054687491}{6000000000}\right),
\qquad
\left(\frac{46367187503}{93000000000},\frac{249999999}{500000000}\right).
\]

The integral of \((e(y)-1/2)_+\) is \(703332378580468201/558000000000000000000\). Directly clipping the signed polygons to those two bands reproduces this rational from their areas.

For sharpness of these area tests, let \(B\subseteq E\) be the compulsory old tile, up to boundaries. Since it is admissible, \(|B_y|\le1/2\) for almost every \(y\). In each horizontal section add the leftmost available points of \(E_y\setminus B_y\) up to mass \(\min(|E_y|,1/2)-|B_y|\). The running integral of its indicator up to horizontal coordinate \(x\) is measurable in \((x,y)\) and continuous in \(x\), giving a measurable selection of this exact area. All of its nonhorizontal sections obey the half-circle bound by inclusion in the raw footprint. Consequently even joint optimization or arbitrary weighting of all these section **mass** inequalities cannot improve the result. Restrictions on the shapes of sections or on compatibility of their heights carry additional information.

## Reproduction

Run the finite membership and obstruction referee first. The direction checker uses exact fractions from the Python standard library.

```sh
python -S work/phase29_cover_referee.py work/phase29_full384.json
python -S work/phase30_direction_exact.py work/phase29_full384.json
```
