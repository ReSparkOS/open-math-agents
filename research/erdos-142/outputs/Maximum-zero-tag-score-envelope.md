# Approximating the full two-score return region by rational polygons

**PROVED ON PAPER + COMPUTED.** Five fixed polygons and 26 open rational trapezoids give an admissible planar tile of area greater than \(2936988731/10^{10}\). For every sufficiently large integer \(N\), this gives

\[
r_3(N)\ \ge\ N\,2^{-2.6590152\sqrt{\log_2 N}} .
\]

The strict coefficient comparison absorbs the error in the generic integer transfer. The eight-polygon area is \(6937277575883/23625000000000\). Just seven of the coarser trapezoids, used with the same five fixed polygons, already give area greater than \(0.2936606459\). The trapezoid certificates use rational arithmetic and the existing bounded height. At mesh denominator \(q\), the squared-distance normalization gives a height cap \(O(q^2)\). This is an improvement in a lower-bound coefficient. The asymptotic order of \(r_3(N)\) remains open. [Eight-polygon comparison](An-eighth-triangle-on-the-zero-tag-sheet.md) · [Height-extension theorem](ZeroTagExtension.lean) · [Integer transfer](PlanarTileIntegerBound.lean)

## The largest permitted middle score

**PROVED ON PAPER.** Write \(L=1/2,\ h=1/3,\ C=9/16,\ t=1/50,\ e=7/50,\ k=10000,\ \eta=1/60000\). On the zero-tag sheet use \(a=1-w_x\), \(b=1-w_y\) and \(n=L-a-b\). The carrier is \(a,b>0\), \(\eta<n<h\). Physical coordinates are \(((1-a)/2,(1-b)/2)\), so physical area is one quarter of the area in \((a,n)\). Keep the two-score height

\[
S(n,a)=\max\left\{(C-a)\left(\frac{n}{C-a}\right)^k,\ 
 (t+L-a-n)\left(\frac{en}{t+L-a-n}\right)^k\right\}.
\]

A zero-tag endpoint with parameters \((a,n)\) must pay \((5/2)S(m,A)\) at middle points with \(2A\le a\). For fixed \(A\), both branches increase with \(m\), so the largest value on the closed carrier occurs at \(m=\min(h,L-A)\). For \(A\le L-h\), both increase with \(A\) along \(m=h\). For \(A\ge L-h\), the two branches become

\[
(C-A)\left(\frac{L-A}{C-A}\right)^k,\qquad
t\left(\frac{e(L-A)}{t}\right)^k .
\]

Both decrease there. The derivative of \((L-A)/(C-A)\) has the sign of \(L-C<0\). Thus with \(u(a)=\min(a/2,L-h)\), the actual supremum over the open carrier with \(2A\le a\) is \(S(h,u(a))\), approached from the interior. The full region satisfying this uniform return test is exactly

\[
\mathcal E=\{(a,n)\text{ in the carrier}:S(n,a)\ge(5/2)S(h,u(a))\}.
\]

The existing Lean extension theorem gives the modular midpoint height inequality whenever this condition holds. It permits retaining the three old polygons and the two one-bit polygons, which together have area \(1312478625317/4500000000000\). These are disjoint from the new zero sheet. For the old polygons this follows from the sumset exclusion in the extension proof. The one-bit polygons and the zero sheet have different physical half-square tags. Restrict the resulting tile to the five fixed polygons and the chosen trapezoids if an exact description is desired. The restriction preserves all height inequalities. [Five polygons and areas](../work/phase9_refined_three_lift.py) · [Proof for all modular rows](ZeroTagExtension.lean)

## A comparison using small rational powers

**PROVED ON PAPER.** Put

\[
U(a)=\max\left\{\frac h{C-u(a)},\frac{eh}{t+L-u(a)-h}\right\},
\quad R_+=\frac{100043}{100000},\quad R_-=\frac{99975}{100000}.
\]

All score prefactors lie in \([t,C]\). Consequently an endpoint ratio at least \(R_+U(a)\) suffices for membership in \(\mathcal E\), while membership requires some endpoint ratio at least \(R_-U(a)\). The rational comparisons used here are \(R_+^k>(5/2)C/t\) and \((1/R_-)^k>C/((5/2)t)\). For both, the first 17 terms of the binomial expansion already establish the strict inequality. For the necessary condition use the middle branch attaining \(U(a)\), whose score is at least \(tU(a)^k\).

For a positive ratio \(s\), at least one endpoint branch reaches \(s\) precisely when

\[
n\ \ge\ G(a,s)
=\min\left\{s(C-a),\frac{s(t+L-a)}{e+s}\right\}.
\]

It suffices to stay above \(G(a,R_+U(a))\). Every point in \(\mathcal E\) lies above \(G(a,R_-U(a))\). Both comparisons apply only inside the carrier.

**PROVED ON PAPER.** There are three formulas for \(U(a)\), separated at \(a=259/1032\) and \(a=1/3\). The first is \(h/(C-a/2)\), the second is \(eh/(t+L-h-a/2)\), and the third is \(eh/t\). This follows by cross multiplication of positive denominators. Thus on each interval, writing \(U(a)=p/(d+fa)\), the two arguments of the minimum are

\[
 \frac{Rp(C-a)}{d+fa},\qquad
 \frac{Rp(t+L-a)}{e(d+fa)+Rp}.
\]

These fractional-linear functions admit rational affine majorants and minorants. For \(g(a)=(A+Ba)/(D+Fa)\) with positive denominator, the second derivative has the sign of \(-F(BD-AF)\). For a convex function the secant is a majorant and the midpoint tangent a minorant. For a concave function their roles reverse. The smaller of the two majorants bounds the true minimum from above, giving a polygonal inner approximation. The smaller of the two minorants with \(R_-\) gives the outer approximation.

## Exact reproduction

**COMPUTED.** Split \([0,1/2]\) at \(1/6,259/1032,1/3\). The first cut accounts for the ceiling \(\min(h,L-a)\). Split each of the four resulting intervals into \(s\) equal parts. Use the majorants just described on each subinterval. Intersect the region above their minimum with the carrier. The checker partitions at every pairwise line crossing and integrates the resulting rational trapezoids. For a strip of width \(w\) and endpoint thicknesses \(v_1,v_2\) the physical area is \(w(v_1+v_2)/8\). Boundary segments have area zero. Use the minorants in the same way for the upper bound.

| Subdivisions \(s\) | Nonempty inner trapezoids | Lower area of five polygons plus inner sheet | Upper area of five polygons plus full uniform-test sheet | Certified upper coefficient |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 7 | 0.2936606459 | 0.2938267767 | 2.6591564 |
| 2 | 10 | 0.2936887013 | 0.2937321074 | 2.6590528 |
| 8 | 26 | 0.2936988731 | 0.2937123404 | 2.6590152 |

The area endpoints in the table are rationals rounded outwards to ten decimal places. To certify the coefficient, the checker bounds each logarithm used in \(c^2\log 2>4\log(1/\theta)\) by the positive atanh series with its geometric tail. A separate horizontal-rectangle implementation gives area exactly \(676663293740429/2304000000000000\) using 1,867 open rectangles; this already exceeds the eight-polygon area by \(152620361/3096576000000\). All the computations use standard Python. Run `python work/phase13_rank_envelope.py` from the research directory. [Rational referee](../work/phase13_rank_envelope.py) · [Output](../work/phase13_rank_envelope.log)

**COMPUTED.** A second checker uses the generated rational vertices as its only input from the envelope calculation. It certifies each proposed trapezoid by finding an endpoint branch that pays both middle ratios all along its lower edge. For each comparison it clears positive denominators, then minimizes the resulting quadratic exactly at its endpoints and, if necessary, its vertex. Higher endpoints pass by monotonicity in (n). It maps the polygons to physical coordinates, checks all interiors are pairwise disjoint by separating axes, and recomputes the total area by the shoelace formula. Run `python work/phase13_rank_envelope_referee.py`. [Independent polygon checker](../work/phase13_rank_envelope_referee.py)

**LEAN-CHECKED.** The reusable midpoint and integer-transfer theorems have Lean proofs. The new envelope, its affine bounds and the areas in this note have the paper and rational-computation certificates described above. The upper area in the table only limits this particular uniform return test on this carrier with this height.
