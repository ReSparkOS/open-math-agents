# An added strip on the outer seam improves the integer three-term bound

**LEAN-CHECKED.** For every sufficiently large integer $N$ there is a set $A\subseteq\{1,\ldots,N\}$ such that every solution of $a+b=2m$ in $A$ has $a=m=b$, and

$$|A|\ge N\,2^{-2.639783862211\sqrt{\log_2 N}}.$$

This improves the team's previous coefficient $2.6398037150075010$. The exponent on $\log N$ is still $1/2$. [Integer statement](BufferedSeamHeadline.lean) · [Coefficient enclosure](BufferedSeamCoefficient.lean)

## The extra points

Keep the old inner witness and the entire continuous outer patch of the [previous construction](Curved-seam-integer-lower-bound.md). Write $(X,Y)$ for a doubled base point. Add the physical lift $(X/2,(1+Y)/2)$ on

$$0.58<X<0.59,\qquad 0.051-0.58(X-0.58)<Y<0.0513-0.58(X-0.58).$$

**LEAN-CHECKED.** Every point of the strip satisfies the linear return guard and fails the old curved guard. Its physical area is $0.01\cdot0.0003/4=3/4000000$. The factor $1/4$ is the lift Jacobian. All earlier points may be kept if their heights are reassigned. [Strip inequalities](BufferedSeamStrip.lean) · [Enlarged geometry](BufferedSeamGeometry.lean)

## Why the height works

**LEAN-CHECKED.** Put $d_0=X-0.17$, $d_1=X-0.19$, $K=10000$ and $[u]_+=\max(0,u)$. On the enlarged outer patch use the convex score

$$V=\max\left\{\tau d_0(Y/d_0)^K,\ d_1[Y/d_1-0.1]_+^K\right\},\qquad \tau=0.1(0.01)^K.$$

The old score gives a positive floor everywhere. The second score is the perspective of a convex increasing function on the nonnegative axis after subtracting the activation threshold. It therefore preserves Jensen's inequality on ordinary base midpoints. Taking the maximum preserves that inequality too. The existing transfer uses $V$ to construct the bounded squared-chord height.

For a mixed row, let $m$ be the base midpoint and $z$ the new endpoint. If $Y_z\ge2Y_m$ and the second score at $m$ is positive, then $Y_m>(X_m-0.19)/10$. The sloping roof $2X_z+Y_z<2b$ now gives $2d_1(m)\ge1.0009d_1(z)$. On the other branch one has $X_m\ge(1+X_z)/2$ and $Y_m\le2b-1-X_z$. All retained third-tag endpoints satisfy the curved guard with pole $0.19$, so in this case also the normalized ratio increases by a factor of at least $1.0009$. Subtracting the positive threshold preserves that multiplicative margin while active. Raising to the power $K$ pays the variation in $d_1$ and doubles the second score. On an added endpoint, $Y_z/d_1(z)>0.11$, so the second score also pays twice the largest possible scaled old score at the midpoint. On every original endpoint the old component already doubles. These facts cover transitions across the activation threshold and across the two branches of the maximum. [Convexity and mixed-row proof](BufferedSeamRank.lean)

## From area to integers

**LEAN-CHECKED.** Twenty rational trapezoids cover a subset of the enlarged outer patch. On the third sheet they use rational tangent lines above the old curved guard, together with the new strip. Adding their area to the old inner-witness floor gives at least $0.29893118$. The squared-chord transfer then gives the integer theorem above. The tangent approximation recovers area already inside the old gate. The strip lies outside it. [Area certificate](BufferedSeamMass.lean)

**COMPUTED.** A separate checker integrates 256 rational vertical slabs without using those tangents. With the old inner area and the two full lifts held fixed, its lower bound for the new third sheet exceeds its upper bound for the entire old third sheet by more than $0.000000146753$. It also tests the new mixed inequalities over the reals and checks both sets of Lean trapezoids. [Exact checker](buffered_seam_referee.py)

## Reproduction

From the research outputs directory run `python buffered_seam_referee.py` with z3-solver installed. For the full formal check use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned Lake project run the following, supplying the path to this research checkout.

    bash /path/to/research/erdos-142/work/phase19_check_shifted_cut.sh phase63_buffered_seam_clean.py

The [clean-build driver](../work/phase63_buffered_seam_clean.py) compiles the transitive project sources into an empty directory and checks a separately stated integer theorem. The [trapezoid generator](../work/phase63_buffer_mass.py) reproduces the finite area file. Independent collaborator review is pending at publication.
