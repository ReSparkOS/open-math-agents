# The zero-tag cutoff for the flat wall

**PROVED ON PAPER.** Fix the old polygons and both odd sheets of the flat-wall tile at trim $\varepsilon=10^{-9}$. Allow any additional zero tags over bases in this same strip. Suppose an admissible height assigns each retained old point a value at most that of each retained new point. Enlarging the zero sheet, with any such height, adds less than $39\varepsilon/56<7\cdot10^{-10}$ of physical area outside the full existing zero sheet. In particular, these choices cannot pass the proposed $10^{-4}$ improvement test. The comparison uses the full curved sheet defined by the fixed score. Its finite inner window is smaller. [Fixed physical geometry](FlatCornerData.lean) · [Existing score cutoff](FlatCornerFootprint.lean)

**LEAN-CHECKED.** The [combined height and area theorem](FlatZeroExtensionBound.lean) directly assumes the physical midpoint inequality, retention of the flat tile, and the comparison of old heights with the retained 10-tag heights. It proves that additional zero sites over this strip have area at most $39\varepsilon/56$, hence strictly less than $7/10^{10}$. No continuity, measurability or boundedness of the height is assumed. The [pointwise exclusion](FlatZeroOrderedHeight.lean) applies the five physical returns and a finite dyadic averaging argument. [Transcript](../work/phase28_extension_bound_lean.log)

## Which middles the original score sees

**PROVED ON PAPER.** Put $L=7/12$, $h=1/4$, $H=3/8$, $\xi=2\varepsilon$, $\delta=3/67$, $C=L-\varepsilon$, $K=L-2\xi$. A base point has deficit abscissa $a$, level $n$, other deficit $b=L-a-n$, and ordinary coordinates $(1-a,1-b)$. Its open strip has $0<a<1/2$ and $\varepsilon<n<R(a)$, where
$$R(a)=\min\{L-a,H,\max(h,h+a-(1/12+\xi-\delta))\}.$$
For a zero endpoint $q=(a,n)$, put $s=a/2$ and $m=R(s)$. Every actual old/new row centered at a new point has middle abscissa $x<s$. The root $R(x)/(C-x)$ is nondecreasing: on any affine segment $r+dx$ its derivative has sign $r+dC\ge0$. Actual odd middles approach $(s,m)$ from the interior. The exact supremum of the middle root on actual rows is therefore $m/(C-s)$. This proves sharpness for the fixed root-ratio criterion. The existing threshold is $n>(1+\varepsilon)m(C-a)/(C-s)$. [Formal zero-return abscissa theorem](FlatCornerGeometry.lean)

## Why changing the ordered height cannot recover the area

**PROVED ON PAPER.** The height evaluated at the odd lift with tag $10$ defines a function $J$ on the whole open strip. Its value agrees with the height of every other occupied tag of the same base: the doubled lifts coincide modulo one, so the two rows with identical endpoints give both inequalities. For any pair in the tag-$10$ sheet whose ordinary base midpoint is still in the sheet, the physical endpoints and their physical midpoint form a row, and its nonnegative chord implies midpoint convexity. Consequently, whenever a closed triangle lies in the strip, the height at any dyadic barycentric average of its vertices is at most their maximum. This uses finitely many ordinary midpoints in the tag-$10$ chart.

**PROVED ON PAPER.** On a mixed row with new endpoint $q'$, new midpoint $r$, and old endpoint $p$, admissibility gives $J(q')+H(p)-2J(r)\ge \operatorname{chord}(p,q')$. The endpoints are distinct since the old and new sheets are disjoint. The chord is strictly positive. The ordering $H(p)\le J(r)$ thus forces $J(q')>J(r)$. It is sufficient to assume this ordering on the rows used below.

**PROVED ON PAPER.** Assume $0<a<6K/7$ and
$$\varepsilon<n<m\frac{K-a}{K-s}.$$
Choose a sufficiently small positive $t$. Two sequences of actual mixed returns are
$$q\to U_t\to V_t\to W_t,\qquad q\to E_t\to B_t,$$
where
$$U_t=(s-t,m-2t),\quad F(x,y)=((K+x)/2,y/2-t),\quad
 V_t=F(U_t),\quad W_t=F(V_t),\quad E_t=(s-t,h-t),\quad B_t=(a,\varepsilon+t).$$
Every middle uses the odd lift with tag $10$. To check these physical rows, for a new endpoint with base $(x,y)$ and middle $(X,Y)$, the old partner is
$$\left(\tfrac12-X+\tfrac{x}{2},\;\tfrac{1-L}{2}+X+Y-\tfrac{x+y}{2}\right)$$
if the endpoint has tag $00$. For a tag-$10$ endpoint add $1/2$ to the first coordinate. The two tag-$00$ steps produce lower-old partners, the three other steps upper-right-old partners. The checker verifies strict membership and the two modular coordinates for every $q$ and $0<t<\min(a/100,(n-\varepsilon)/10,\varepsilon/10)$.

**PROVED ON PAPER.** As $t$ tends to zero, the segment $U_tW_t$ tends to part of the line connecting $(s,m)$ to $(K,0)$. Its right endpoint tends to abscissa $(3K+s)/4>a$. The assumed strict inequality on $n$ puts $q$ strictly below that line. For small positive $t$, $q$ is therefore strictly inside the genuine triangle with vertices $U_t,W_t,B_t$: the top segment brackets its abscissa, and $B_t$ is directly below $q$. The leftmost and highest vertex is $U_t$. The shoulder part of the roof is nondecreasing, and all other restrictions on the strip are linear; consequently the full closed triangle lies in the open strip. Every vertex has height strictly below $J(q)$ by the five physical rows.

**PROVED ON PAPER.** Hold the positive $t$ and the vertices $U_t,W_t,E_t$ fixed. Any sufficiently small perturbation $B'$ of $B_t$ remains an odd return from $E_t$: the new base remains in its open strip, and its old partner varies affinely and stays strictly inside the upper-right polygon. The endpoint and old partner remain distinct. Write $q=\alpha U_t+\beta W_t+(1-\alpha-\beta)B_t$ with all three coefficients positive. Approximate $\alpha,\beta$ by dyadic numbers $\alpha',\beta'$ and set
$$B'=\frac{q-\alpha'U_t-\beta'W_t}{1-\alpha'-\beta'}.$$
Then $B'$ is as close to $B_t$ as desired; it remains strictly to the right and below $U_t$, so the triangle with $B'$ also lies in the strip. All three vertices still have height below $J(q)$. The dyadic average defining $q$ gives a contradiction by finitely many applications of midpoint convexity. No limiting height values, measurability, boundedness, or continuity of the height are needed.

**PROVED ON PAPER.** There is also a test for any height that interleaves the two layers. Set $d(a)=\min(a/4,1/16)$. The ordinary horizontal endpoint separations of the two first steps and the final $E_t$ step are $a/2+t$ before perturbing $B_t$. The first and second upper-child steps have separations $(K-s+t)/2$ and $(K-s+t)/4$. Each is strictly larger than $d(a)$, and the bottom perturbation can be small enough to keep this strict margin. If all five old partners satisfied $H(p)<J(r)+d(a)^2$ at their respective middles $r$, each of the mixed inequalities would again force a strict decrease. Consequently admitting any point in the excluded open range forces $H(p)-J(r)\ge d(a)^2$ on at least one of these five actual rows, even for an unordered height.

**LEAN-CHECKED.** Lean verifies the five genuine physical rows above, their chord separation in the first coordinate, and a whole open neighborhood of permissible bottom returns. All three axiom reports use only the standard axioms. [Physical paths and neighborhood](FlatZeroReturnPaths.lean) · [Kernel transcript](../work/phase28_flat_zero_paths_lean.log)

## Physical area missed by the obstruction

**PROVED ON PAPER.** For $a<6K/7$, only the gap between the two thresholds can contribute additional area; equality on the lower graph has area zero. Its width in $n$ is
$$m\left[\varepsilon\frac{C-a}{C-s}
        +\frac{(C-K)(a-s)}{(C-s)(K-s)}\right]<3\varepsilon,$$
using $m\le3/8$, $a-s\le1/4$, $C-s,K-s>33/100$, and $C-K=3\varepsilon$. The exceptional range $6K/7\le a<1/2$ has width $24\varepsilon/7$ and height at most $3/8$. After the physical Jacobian $1/4$, the total additional area is bounded by
$$\frac14\left(\frac12\,3\varepsilon+\frac{24\varepsilon}{7}\frac38\right)
=\frac{39}{56}\varepsilon.$$
The proof imposes no particular analytic form on the ordered height. Heights interleaving the values on old and new points, or constructions deleting some of the fixed odd points, lie outside this conclusion.

**LEAN-CHECKED.** Lean verifies the strict barycentric enclosure inside an open convex chart of actual odd points, the pointwise difference of the two floors, and the physical Lebesgue area bound from that pointwise obstruction. The area calculation includes both boundary graphs and applies to arbitrary subsets of the exceptional region. [Triangle and chart](FlatZeroTriangle.lean) · [Physical area theorem](FlatZeroFloorGap.lean) · [Triangle transcript](../work/phase28_flat_zero_triangle_lean.log) · [Area transcript](../work/phase28_flat_zero_gap_lean.log)

**COMPUTED.** Eight exact counterexample queries check the five physical rows for the open parameter families, the bracketing inequalities, the monotone root, and the threshold discrepancy. Run with Python 3 and the z3-solver package.

    python work/phase28_zero_returns.py

[Exact checker](../work/phase28_zero_returns.py) · [Transcript](../work/phase28_zero_returns.log)
