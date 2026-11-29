# A full-width second layer for the trimmed EHPS tile

**PROVED ON PAPER + COMPUTED.** Retain the entire EHPS tile at trim \(\varepsilon=1/60\) in the lower vertical half. In the upper half, keep the planar set constructed below, over the **full** interval \((1/2,1)\). The resulting admissible volume is

\[
\frac{4082136251}{28800000000}=0.1417408420\ldots .
\]

The added volume is \(57408753/38000000\) times the addition from the earlier width-\(1/6\) construction on the identical starting tile. Both volumes remain below the limiting product \(7/48\). The new height also certifies the planar union, with quantitative slack for different endpoint colours. [Rational checker](../work/phase9_widen_rank.py) · [Earlier width-1/6 construction](Shortened-interval-gluing.md)

## The footprints

Write \(P=T_{1/60}\), \(L=1/6\), \(\eta=1/60000\). The first EHPS polygon has \(x>1/2\) and \(2/3<x+y<7/6\). The two other polygons have \(7/6+\varepsilon<x+y<17/12\). Let

\[
V=\{v\in(0,1)^2:11/6<v_x+v_y<11/6+\varepsilon\}.
\]

**COMPUTED.** This open trapezoid is disjoint from the torus sumset \(P+P\). The checker intersects it with each rational Minkowski sum of a pair of the three published closed polygons, at all four possible torus shifts. Every intersection has zero area. An intersection of the two open interiors would itself be open. The area of \(P\) is \(4063/14400\) and the area of \(V\) is \(19/7200\). [EHPS, Definition 4.1](https://arxiv.org/html/2406.12290v1#S4) · [Rational checker](../work/phase9_widen_rank.py)

Parametrize a point \(v\in V\) by

\[
a=1-v_x,\quad b=1-v_y,\quad n=v_x+v_y-11/6,\qquad a+b+n=L.
\]

The upper planar footprint \(Q\) consists of points \((v+i)/2\), with a tag \(i\in\{0,1\}^2\). Keep both tags \((0,1),(1,0)\) when \(n>\eta\). Also keep \((0,0)\) on the rectangle

\[
1/12<a<1/8,\qquad 1/64<n<1/60 .
\]

The two-colour stack is \(P\times(0,1/2)\cup Q\times(1/2,1)\). The disjointness of \(V\) and \(P+P\) excludes any row from two old endpoints to a new middle. It also implies \(P\cap Q=\varnothing\).

## Ordering the mixed rows with new middle

**PROVED ON PAPER.** Consider a planar modular row \(p+q=2r\) with \(p\in P\) and \(q,r\in Q\). Subscripts \(q,r\) on \(v,a,b,n\) refer to their doubled coordinates.

* If \(q\) has one tag bit equal to one, its ordinary sum is \(17/12+n_q/2\). The sum for \(p\) must be congruent to \(17/12+n_r-n_q/2\) modulo one. Subtracting one gives a value below \(2/3\), and adding one exceeds the unit square's maximum sum. All old sums are at most \(17/12\), so \(n_q\ge2n_r\).
* If \(q\) has tag \((0,0)\), the ordinary coordinates of \(p\) are \((1/2-a_r+a_q/2,1/2-b_r+b_q/2)\). Each lies strictly between zero and one. Their sum is \(1-L/2+n_r-n_q/2<7/6\), so membership in \(P\) requires the first coordinate to exceed \(1/2\). Thus \(a_q>2a_r\).

These different decreases can be handled by one convex function. Put \(C=1/2\), \(k=48\),

\[
f(n,a)=\frac{n}{C-a},\qquad R(n,a)=(C-a)f(n,a)^k .
\]

For the first two tags the ratio \(f_q/f_r\) is at least \(2(C-L)/C=4/3\). For the third tag it is at least

\[
\frac{1/64}{1/60}\frac{C-a_q/2}{C-a_q}\ \ge\ \frac{33}{32}.
\]

Here \((C-a/2)/(C-a)\) increases with \(a\), and the third tag has \(a_q>1/12\). Consequently \(R_q/R_r\ge((C-L)/C)(33/32)^{48}\ge5/2\). In particular \(R_q-2R_r\ge R_q/5\). On every retained lift \(R\ge R_*=(C-L)(\eta/C)^k>0\).

For rows with all three points in \(Q\), the doubled coordinates form an ordinary midpoint row and endpoint tags agree coordinatewise. Indeed all \(v\)'s lie in \([5/6,1]^2\), and the integer vector \(v_q+v_{q'}-2v_r\) has both coordinates of magnitude less than one. It vanishes, and parity gives the tag equality. Thus \(a,n\) also form ordinary midpoint rows. The function \(R\) is convex: its second directional derivative is

\[
k(k-1)n^{k-2}(C-a)^{-k-1}\big((C-a)\,dn+n\,da\big)^2\ge0 .
\]

## The explicit height

**PROVED ON PAPER.** Normalize the EHPS height \(H_P\) on \(P\) to lie between zero and \(M\). Use this height on old planar points. On new planar points take

\[
H_Q(q)=K+D R(n_q,a_q)+\tfrac12\|v_q\|^2,\qquad
K=2M+3,\quad D=5(K+5)/R_* .
\]

For a mixed row with middle in \(Q\), its gain is at least \(-K+D R_*/5-2=3\). For a row with middle in \(P\) and at least one endpoint in \(Q\), the gain is at least \(K-2M=3\). These gains pay for the ordinary planar squared distance, at most two, and leave an extra unit. For rows wholly inside \(Q\), the final quadratic term gives precisely the ordinary planar squared distance, by the tag and midpoint identities, and \(R\) contributes nonnegative gain. Old rows retain their EHPS certificate. These arguments include repeated endpoints.

To lift to both full vertical halves, add \(2((z\bmod 1/2)-1/4)^2\) to the planar height. This gives exactly the squared vertical chord for same-colour endpoints and leaves a deficit of at most one otherwise. The extra mixed-row unit covers that deficit. The finite height bound is independent of the cubic grid side \(q\). Scaling by \(2q^2\) and rounding down gives height cap \(O(q^2)\), exponent \(2/3\) in the grid order \(q^3\). [Full-half lift proof](Two-colour-planar-lift.md) · [Lean certificate for the coordinate lift](NarrowLayerGluing.lean)

**COMPUTED.** Discarding \(n\le\eta\) removes area \(L\eta-\eta^2/2\) from \(V\). The third tag's rectangle has area \(1/23040\), since \((a,n)\) are area-preserving coordinates. Each tag contributes one fourth of its retained doubled-base area. Hence \(|Q|=19136251/14400000000\). The stated volume \((|P|+|Q|)/2\) exceeds \(|P|/2+|V|/4\) by \(15139/3200000000\). Run the checker with standard-library Python from the research directory. [Reproduction script](../work/phase9_widen_rank.py)
