# A rational paired-slant tile at $d=13/42$

**PROVED ON PAPER with exact computational checks.** There is a fixed measurable planar tile of area at least $0.29627013054$ carrying a bounded measurable height whose midpoint gain is the squared ordinary endpoint distance. Consequently, for all sufficiently large $N$,

\[
r_3(N)\ge N\,2^{-2.649540\sqrt{\log_2 N}}.
\]

The strict slack in the coefficient absorbs the lower-order term in the general tile-to-integer theorem. The estimate improves the earlier fixed paired-slant witness. The order of the exponent remains $\sqrt{\log N}$. [General transfer](PlanarTileIntegerBound.lean) · [Earlier witness](Paired-slant-positive-witness.md)

## Explicit set

Take $d=13/42, L=8/13, \xi=1/98, \lambda=23/42, \mu=33/29, e=10^{-9}$. Set $A=25/42, B=23/21, c=31/26$. The old set consists of the following three open subsets of the unit square, all subject to $s=x+y<c$. Write $\tau(s)=\xi[\lambda+2\mu(c-s)]$.

* $x>1/2,\quad A<s<B$.
* $x>1/2,\quad B+e<s,\quad y<1/2-\tau(s)$.
* $x<1/2,\quad y>1/2,\quad B+e<s,\quad 3/2+e-\tau(s)<s+x$.

For the new sheets let $h=L-d, T=B-1, D=1/2-h, v=\min((d-T)/2,D/2), H=h+v, K=(H-D)/2$. Set $C_0=L-\xi, C=C_0+e, b_0=T+\tau(B), g=1-2\xi\mu$, and

\[
 U(a)=\min\{L-a,H,h+\max(0,(a-b_0)/g)\}.
\]

Use $0<a<1/2, e<n<U(a), b=L-a-n$ and doubled coordinates $w=(1-a,1-b)$. With $z=D+2n$, also impose the union of three open conditions

\[
 n>K\quad\lor\quad nC_0<z(C_0-a)\quad\lor\quad
 [z>h\ \land\ n(C_0-b_0-g(z-h))<z(C_0-a)].
\]

Include $(w+(i,j))/2$ for tags $(1,0),(0,1)$. Also include the $(0,0)$ lift if

\[
       (1+e)U(a/2)(C-a)<n(C-a/2).
\]

Deleting or retaining interior roof-seam points at $n=h$ can affect admissibility. Here the defining condition is **strictly** $n<U(a)$, equivalently $n<h$ or $a>b_0+g(n-h)$, in addition to $n<H,L-a$.

## Midpoint certificate and height

**COMPUTED.** The real-polynomial verifier searches for counterexamples to the following claims at every allowed pair of integer carries and relevant tags. It uses exact rational coefficients and returns 211 unsatisfiable queries. In the notation below a new endpoint is subscripted $e$ and the middle is subscripted $m$. [Verifier](../work/phase23_slant_parameter_certificate.py) · [Transcript](../work/phase23_slant_parameter.log)

1. The old and new portions are disjoint. Two old endpoints cannot have a new middle. Three new sites on a modular midpoint row have the same *endpoint* tags and an ordinary midpoint in doubled coordinates.
2. For odd new endpoint and old partner, $n_e>2n_m$. Above old level $B$, the geometry gives $n_e(C_0-a_m)\ge n_m(C_0-a_e)$. Below $B$, $n_e>D+2n_m, n_m<K$ and the displayed guard implies the same inequality. The positive displacement $C-C_0=e$ yields $n_e/(C-a_e)\ge(1+e)n_m/(C-a_m)$.
3. For a zero-tag endpoint and an old partner, $2a_m<a_e$, and the zero score implies the same root gain. A zero-score point has $n>K$.
4. All-old midpoint rows have nonnegative integer total carry. When the carry vanishes and the endpoint levels differ by less than $e$, the squared folded first-coordinate residual pays $(x_1-z_1)^2/2$.

**PROVED ON PAPER.** On the old part use $h_0=(24/e^2)s^2+6(x\bmod(1/2))^2$. For positive total carry $t\ge1$, the level-square gain is $(s_x-s_z)^2/2+t(s_x+s_z+2s_y)/2\ge1/2$, since $s_x,s_z>A>1/2$. For carry zero, separated endpoint levels give gain at least $e^2/2$, and close levels use the fourth certificate above. The scalar EHPS height inequality now pays the squared chord. [Scalar height inequality](AnisotropicMidpoint.lean)

Use the rank $J=(C-a)[n/(C-a)]^k$ with $k=13{,}384{,}328{,}246$. The checker verifies $(C-1/2)(1+ke)/C>5/2$. Thus the root gain on every mixed return gives $J_e\ge(5/2)J_m$. The rank is convex on ordinary midpoint rows and lies between $j_*=(C-1/2)(e/C)^k>0$ and $C[H/(C-1/2)]^k$. [Perspective midpoint lemma](CriticalCutRank.lean)

Take $M=96/e^2+2, V=2M+3, W=2(V+6)/j_*$. A new site's height is $V+WJ+\lVert w\rVert^2/2$. Its norm term at an ordinary doubled-coordinate midpoint has gain $\lVert w_x-w_z\rVert^2/4$, exactly the physical squared chord of two equal-tag endpoints. A mixed return with a new middle has gain at least $Wj_*/2-V-2\ge2$. At an old middle a single new endpoint gives gain at least $V-2M>2$. This yields a measurable bounded height on the explicit union. Multiplication by $2m^2$ and taking integer parts gives height cap $O(m^2)$ on a translated side-$m$ grid: a nonconstant row has squared endpoint distance at least $1/m^2$, and the rounding loss is strictly less than two. Repeated endpoints retain a nonnegative gain by monotonicity of the rounding map.

**LEAN-CHECKED.** The entire old-height inequality is kernel-checked for this point and, more generally, for any paired wall whose shifted level has Lipschitz constant $K>0$, with upper-left separator $Ke$ and the explicit cap hypotheses. The mixed-row theorem takes actual physical midpoint coordinates, obtains their level advance and wall clearance, and proves the upper odd root inequality for any qualifying wall function. The tangent test and the rational choices $23/42,33/29$ are also checked. The full fixed-point transfer above still uses computational certificates for the remaining geometric cases and area. [Old-height theorem](ParametricSlantOld.lean) · [Physical upper-return theorem](ParametricSlantMixed.lean) · [Tangent certificate](ParametricSlantUpper.lean) · [Old-height log](../work/phase23_slant_parameter_old_lean.log) · [Physical return log](../work/phase23_slant_parameter_mixed_lean.log) · [Tangent log](../work/phase23_slant_parameter_lean.log)

The wall theorem allows a larger separator than the optimal Lipschitz bound. For instance a 2-Lipschitz shifted level admits separators $2e$ and $4e$. Only the left wall changes. When both upper old sections remain unclipped, changing its separator from $e$ to $Ke$ for $K\ge1$ costs exactly $(K-1)e(c-B-e)$ in area. The Lean lemmas `minFrame` and `widen_subset` also cover taking a finite lower envelope of walls and enlarging its separator. A changed roof or newly proposed lower mixed return must still satisfy the remaining physical tests.

## Independent mass checks

**COMPUTED.** The first verifier integrates the four pieces of $U$ and evaluates the zero-sheet floor by integrating $U(a/2)(C-a)/(C-a/2)$. The logarithms have outward rational series bounds. The low guard's removed area is bounded by monotone products on two intervals of 16,384 rational bins each. It returns an area in $[0.29627013054,0.29627015543]$, with $2\sqrt{\log_2(1/\theta)}\in[2.6495394242,2.6495395158]$. All three new sheets include the physical area factor $1/4$.

A second calculation clips the old polygons directly, slices new sheets in the **other coordinate**, and computes an inner bound for the zero-score intervals by enclosing quadratic roots with rational square-root bounds. It independently proves area at least $16985019239206063596403/57330000000000000000000>0.29626756$. That coarser calculation already separates this positive-trim tile from the earlier enclosure. [Independent verifier](../work/phase23_slant_parameter_area_referee.py) · [Independent transcript](../work/phase23_slant_parameter_area_referee.log)

From the repository root, with Python 3.10+ and `z3-solver` installed, run

```sh
python work/phase23_slant_parameter_certificate.py --d 13/42 --L 8/13 --xi 1/98 --lam 23/42 --mu 33/29
python work/phase23_slant_parameter_area_referee.py
```
