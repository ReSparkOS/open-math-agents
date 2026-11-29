# Two endpoint comparisons force a sharp planar area bound

**PROVED ON PAPER + COMPUTED.** The planar construction of Elsholtz, Hunter, Proske and Sauermann approaches area $7/24$. Its proof controls carries by comparing ordinary coordinate sums. Keeping two of those comparisons and the omitted quadrant forces the same area ceiling, even for an arbitrary measurable set and an arbitrary admissible real height. The proof below works when both mixed quadrants occur on any number of the same diagonals. [Published construction, Fact 4.3 and Lemma 4.4](https://arxiv.org/html/2406.12290v1#S4)

## The endpoint theorem

**PROVED ON PAPER.** Let $S$ be a positive-measure Lebesgue-measurable subset of the unit square, viewed in the torus. Write $x=(a_x,b_x)$, $s_x=a_x+b_x$, $t=\operatorname{ess\,inf}_{S}s_x$ and $v=\operatorname{ess\,sup}_{S}s_x$. Assume $S$ supports a height for which distinct endpoints in a modular midpoint triple have sum of heights strictly greater than twice the middle height, and the two occupied points of any equal-double pair have equal height. Suppose the following hold.

1. Almost every point has at least one coordinate $\ge 1/2$.
2. Almost every point with both coordinates $\ge 1/2$ has $s_x\le t+1/2$.
3. For almost every pair $(x,z)$ in $S\times S$, if $s_x+s_z<2v-1$, then $a_x+a_z\ge1$.

Then $\mu(S)\le7/24$. This constant is sharp as a supremum. For small fixed positive trimming parameters the published sets have $t=2/3$, $v=17/12$, satisfy these comparisons by Fact 4.3 and the defining polygons, and approach $7/24$ as the trimming vanishes. Their squared-distance heights have cap exponent $1$ when the size parameter is the product of two comparable coprime grid moduli. The upper theorem applies regardless of the height cap.

**PROVED ON PAPER.** Replace $S$ by its points of density one belonging to $S$ and discard null exceptional points in the first two conditions and outside $[t,v]$. Every remaining pair obeys the third condition, including a point paired with itself. Indeed, a violation has two strict inequalities. Small neighborhoods about its endpoints would produce a positive-measure product of violating pairs. The first two conditions give $t\ge1/2$ and $v\le\max(3/2,t+1/2)\le t+1$. At levels above $t+1/2$ only the mixed quadrants can occur, and their ordinary sums are at most $3/2$.

**PROVED ON PAPER.** Fix $t<v'<v$ and put $K'=2v'-1$, $u=K'-t$, $c=t+1/2$. Work with the part of $S$ below $v'$. Start with $u\ge t$. Pair each $t<s<v'-1/2$ with $r=K'-s$ in $(v'-1/2,u)$. These intervals lie below $v'$ because $v'\le t+1$. Each lower level is below $c$ and below $3/2$, so its entire high-first-coordinate allowance is the interval $[1/2,E(s)]$ with $E(s)=\min(s,1)$, up to endpoints. This interval has length at most $1/2$. All its occupied points have first coordinate at least $1/2$, by applying condition 3 to a point twice.

**PROVED ON PAPER.** If the lower section is occupied, let $m$ be the infimum of its first coordinates. At least $m-1/2$ of its allowance is unused. Since $s+r=K'<2v-1$, every first coordinate on the upper section is at least $1-m$. The upper section's entire extra part with first coordinate below $1/2$ therefore has length at most $m-1/2$. If the lower section is empty, choose an occupied level $s_0<s$, which exists by the definition of $t$. Any point there has first coordinate at most $E(s)$, and $s_0+r<K'$. The upper extra part then has length at most $E(s)-1/2$, paid for by the entire empty lower interval. On the upper level the remaining high-first-coordinate part fits the one-mixed-quadrant allowance, including high-high points only below $c$. Thus the sum of the two one-quadrant allowances bounds the two actual section lengths. Reflection preserves level measure, so this inequality can be integrated without any choice of a measurable function $m(s)$.

**PROVED ON PAPER.** On $u<r<v'$ both mixed quadrants can be counted. Admissibility and the circle theorem bound each measurable section by $1/2$. Integration gives precisely the bound $U(t,u)$ defined below. If $u<t$, use both mixed quadrants on all occupied levels up to $v'<t+1/2$ and extend the upper integration endpoint to $t+1/2$. This gives the bound $U(t,t)$. Both parameter choices belong to its certified triangle. Taking $v'\uparrow v$ proves the claim, since a single level has area zero. [Circle theorem](CircleHeightOptimum.lean) · [Exact maximization certificate](../work/phase3-band-envelope.json)

**PROVED ON PAPER.** A quantitative consequence gives a test for a proposed improvement. If its area is $7/24+\eta$, deleting less than $\eta$ area cannot make all three conditions true. Indeed any remaining admissible subset satisfying them has area at most $7/24$. In particular, with the first two conditions in force, any gain requires a positive product measure of endpoint pairs violating the third. Their actual modular middles provide a concrete place to test which height inequalities the construction would still have to satisfy.

**LEAN-CHECKED.** The real-length inequality used on each pair of sections is formalized for arbitrary subsets of the line. It combines the occupied and empty cases by adding a virtual endpoint $E(s)$ to the lower section. Lean reports only propositional extensionality, classical choice and quotient soundness. The integration step and the reduction from the endpoint comparisons are proved above on paper. [Lean source](DiagonalSliceCharge.lean)

## The two-parameter area envelope

**PROVED ON PAPER + COMPUTED.** The supremum of admissible area in the following family is exactly $7/24$. The family permits arbitrary measurable shapes, arbitrary heights and two independent real parameters. Below a chosen diagonal level, the permitted mixed quadrant can even change from one diagonal to the next. Equality in the integrated upper bound requires the published parameter values $t=2/3$ and $u=7/6$.

**Definition.** Use representatives $(a,b)\in[0,1)^2$ and the ordinary sum $s=a+b$. Call a coordinate low if it is below $1/2$ and high otherwise. Suppose there exist $0\le t\le u\le2$ for which the following restrictions hold almost everywhere.

- The set uses only levels $t\le s\le(1+t+u)/2$.
- Both coordinates cannot be low. Both can be high only for $s\le t+1/2$.
- On almost every level $s<u$ at most one of the two mixed quadrants is used, up to sets of section length zero. Either mixed quadrant may be chosen at each level. From $u$ upwards both are available.

**PROVED ON PAPER.** The hypotheses abstract the two comparisons in the primary-height proof of Elsholtz, Hunter, Proske and Sauermann. In their construction a pair of endpoints with first-coordinate average below $1/2$ has sum of levels greater than $t+u$. A middle with both coordinates high has level at most $t+1/2$. Our upper theorem assumes the displayed geometry only and then allows any admissible height. The published regions obey the hypotheses and have areas tending to $7/24$, proving sharpness as a supremum. Each fixed published region approaching the bound has the planar cap exponent $1$ in the product modulus of two comparable coprime coordinate grids. [Definition 4.1 and Lemma 4.4](https://arxiv.org/html/2406.12290v1#S4)

## The upper certificate

**PROVED ON PAPER.** On a fixed ordinary level $s$, parametrization by the first coordinate identifies the section with a subset of a coset of the unit circle in the torus. Its induced coordinate measure is $da$. The midpoint inequalities restrict to that circle without any measurability requirement on the height. The sharp circle theorem bounds the section length by $1/2$. The length available in each mixed quadrant is $L(s)=\max(0,\min(s-1/2,3/2-s))$. The high-high quadrant has length $K(s)=\max(0,\min(s-1,2-s))$. Thus the total area is at most
$$
U(t,u)=\int_t^{(1+t+u)/2}\min\left(\tfrac12,(1+\mathbf1_{s\ge u})L(s)+\mathbf1_{s\le t+1/2}K(s)\right)\,ds.
$$
The change of coordinates $(a,b)\mapsto(a,s)$ has unit Jacobian. The argument remains valid when distinct ordinary levels project onto the same circle coset. [Lean-checked circle bound](CircleHeightOptimum.lean)

**COMPUTED.** The maximum of $U$ on the entire real parameter triangle is exactly $7/24$. The search includes parameters outside the range used in the published example. The integration knots are $0,1/2,3/4,1,5/4,3/2,2,t,u,t+1/2,(1+t+u)/2$. Within any region of the parameter plane on which their order stays fixed, the integral is a quadratic polynomial. The certificate partitions the parameter triangle into 88 triangles. An independent referee verifies disjoint interiors, total area and knot order. It integrates the actual quadrant intersections at each triangle's three vertices and three edge midpoints. Those six values determine all six degree-two Bernstein coefficients of $7/24-U$. All 528 coefficients are nonnegative. Because the Bernstein basis consists of nonnegative functions, this proves the bound everywhere. Every vertex except $(2/3,7/6)$ has strictly positive deficit, so that is the only equality point of the envelope. The upper bound does not assert that the supremum is attained by a single tile. [Rational certificate](../work/phase3-band-envelope.json) · [Generator](../work/phase3_band_envelope.py) · [Independent referee](../work/phase3_band_referee.py)

**IDEA.** A profitable patch has to escape this envelope for every choice of its two parameters. For example, a construction could admit a high-high middle above $t+1/2$ while arranging its surrounding holes to block the particular endpoint pairs that would violate the height inequality. It could also allow some increasing carries whose secondary or variance gain pays the required cost. Either route needs a bounded quantitative height on the full set. This theorem gives no upper bound of $7/24$ for the unrestricted plane.

## Reproduce

~~~sh
python work/phase3_band_envelope.py work/phase3-band-envelope.json
python work/phase3_band_referee.py work/phase3-band-envelope.json
~~~

