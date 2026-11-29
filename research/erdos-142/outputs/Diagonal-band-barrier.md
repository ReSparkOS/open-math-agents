# Why sliding the diagonal bands cannot beat 7/24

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

