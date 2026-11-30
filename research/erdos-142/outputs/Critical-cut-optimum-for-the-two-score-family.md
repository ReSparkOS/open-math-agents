# Exact supremum in the strip-and-two-score construction

**PROVED ON PAPER.** In the family specified below the supremum of the certified planar areas is

    θ* = 77/288 + (5/96) log(5/3).

One construction approaching this value uses a single perspective score and the cut c=31/24. The associated integer lower-bound coefficient is 2√log₂(1/θ*). This is an optimum for the stated mixed-return height criterion and family of full one-bit sheets. Optimality among arbitrary planar tiles or arbitrary admissible heights remains open.

**COMPUTED.** Exact rational enclosures from the [area and rank verifier](../work/phase15_family_certificate.py) are

    0.2939666123489231 ≤ θ* ≤ 0.2939666123489232,
    2.6580261748445754 ≤ 2√log₂(1/θ*) ≤ 2.6580261748445760.

A single finite-exponent, positively trimmed example has area at least 3527591839600000309/12000000000000000000, or 0.29396598663333334. These certificates are separate from the previous Lean-checked seven- and eight-polygon claims.

## Family and the two actual returns needed for the upper bound

**PROVED ON PAPER.** Use the three possibly trimmed EHPS old polygons below the ordinary level c, as in the [three-lift construction](Three-lift-planar-lower-bound.md). For 7/6≤c<17/12, put

    L=3−2c,     max(0,L−1/2)≤η<h≤L−1/6,     d=L−h,     D=2c−7/3=2/3−L.

The doubled bases are (1−a,1−b), where a,b>0, η<n<h and n=L−a−b. Both one-bit tags occur throughout this strip. A zero-tag subset may be chosen arbitrarily. On new sites take the maximum of the two perspective ranks, proportional to nᵏ/(C−a)^(k−1) and nᵏ/(t+b)^(k−1), with arbitrary positive relative coefficients, k≥1, C≥L−η and t≥0, wherever finite and positive on the strip. Either score can be omitted. The mixed criterion requires rank at a new endpoint to exceed middle rank by a fixed factor greater than one on all actual old-to-new returns. The lower example uses the usual factor 5/2. At positive cutoffs, limiting inequalities below are understood by approaching from the interior.

The half-width condition L−η≤1/2 is automatic when c≥5/4. It keeps all the doubled-base coordinates in a half box, as required by the construction. If c≤7/6 and this box condition holds, only the old lower polygon can remain. It has area at most 7/36, whereas the three new tags together occupy at most 3/32 because a+b<1/2. The resulting bound 83/288 is below 7/24. For c≥17/12 the stipulated positive strip height is impossible. Two geometric facts about actual rows suffice in the remaining range.

1. Given a zero endpoint (a,n), a one-bit middle can approach (A,h) with A=min(a/2,d). Indeed the corresponding old point is (1/2−A+a/2,1/2−B+b/2), where B=L−A−h. Approach with A<a/2 and middle level below h. The old first coordinate then exceeds 1/2. Its level approaches c−1/2+h−n/2, which is above 2/3 and below 7/6 in the stated range. This point lies in the old lower polygon. In particular a passing endpoint must have rank at least the fixed factor times J(A,h).
2. Write ℓ=max(0,(h−D)/2), K=L−ℓ and H=h−ℓ. Whenever η<m<ℓ, there are lower-old returns whose one-bit endpoint tends to (0,D+2m) and whose new middle tends to (L−m,m), both in (a,n) coordinates. Take tag (1,0) at the endpoint. In the limit its old partner has first coordinate 1−L+m>1/2 and second coordinate 1/2+(L−D−2m)/2. Its level is 7/6. A small decrease of the middle level or increase of the endpoint level places the old point strictly inside the lower polygon. The same limiting inequality at m=ℓ follows as m increases to ℓ. Thus J(L−m,m)≤J(0,D+2m)≤J(0,h). This is a necessary one-bit test whenever η<ℓ. Conditions that separately require each score to dominate every middle score can be strictly stronger.

For orientation, if C>L, the unshifted limiting root score is F(a,n)=max{n/(C−a), λn/(t+L−a−n)}. At any lower-old one-bit return with endpoint level e and middle level m one has e>2m+D. The smallest endpoint score at fixed e is F(0,e); the largest middle score at fixed m is F(L−m,m), which increases with m. Fact 2 realizes both corners simultaneously. Hence checking F(0,D+2m)≥F(L−m,m) throughout η≤m≤ℓ exactly tests the non-strict limiting comparison on this branch. Strict uniform ratios are sufficient to pass to a finite exponent. Equal limiting ratios alone do not establish a finite factor.

## Sharp upper envelope

**PROVED ON PAPER.** Suppose first that η<ℓ. At an endpoint horizontal parameter a<min(2d,K), set A=a/2 and z=(K−a)/(K−A). The point

    (a, ℓ+Hz) = z(A,h)+(1−z)(K,ℓ)

lies on the segment joining an actual highest-level middle to the one-bit corner of Fact 2. By convexity of J, Fact 2 and monotonicity in a,

    J(a,ℓ+Hz) ≤ max{J(A,h),J(K,ℓ)} = J(A,h).

Monotonicity in n and Fact 1 exclude the entire region n≤ℓ+Hz from a passing zero sheet. For a≥2d with a<K the same argument uses A=d; the entire b=0 boundary between (d,h) and (K,ℓ) is excluded. If a≥K, then n≤ℓ and, by Fact 2 at m=n, J(a,n)≤J(L−n,n)≤J(0,h). The following formula consequently bounds four times the zero-tag area:

    Z₄(K,d) = ∫₀^min(K,2d) [(d−a/2)(K−a)/(K−a/2) − max(0,d−a)] da.    (1)

Here the upper b-boundary is (d−A)z, and the lower b-boundary comes from n<h. The integrand is nonnegative because K≥d. The factor four converts physical areas to doubled-base areas.

**PROVED ON PAPER.** For η≥ℓ the lower-old corner may be outside the strip. A positive η cannot circumvent the whole-area bound. At each passing zero the component attaining its maximum must beat that same component of the limiting middle (A,h), with A=min(a/2,d). The first score implies n/h≥(C−a)/(C−A), since the denominator ratio is ≤1 and its exponent in the kth root is 1−1/k. This ratio is at least (L−η−a)/(L−η−A). For the second score passing requires b≤d−A; the same comparison and t≥0 give n/h≥(L−a)/(L−A), a stronger inequality. Therefore any passing zero satisfies

    n ≥ h (L−η−a)/(L−η−A).

For 0≤a≤L−η≤K, this threshold lies at most η below ℓ+H(K−a)/(K−A). Indeed with k_S=(S−a)/(S−A), the difference is ℓ(1−k_{L−η})+H(k_K−k_{L−η}). The first term is at most ℓ. The second is at most η−ℓ since H≤K−A and a−A≤L−η−A. For a≥2d the comparison threshold ℓ+Hk_K equals the physical ceiling L−a. Thus, in the units of (1), the excess zero area over Z₄ is at most Lη. The two full one-bit tags lost area η(2L−η)≥Lη relative to η=0. Their loss pays for all possible excess. This argument also applies to nonnegative shifts n↦(n−s)₊ whenever the active middle has h>s, because (n−s)/(h−s)≤n/h.

## Optimal cut and strip

**PROVED ON PAPER.** Write P₀(c) for the untrimmed old area; trimming reduces the upper bound. The preceding arguments give four times total physical area at most

    4P₀(c) + L²−d² + Z₄(K,d) − max(0,L−1/2)².

For the final deduction in this bound, if η<ℓ the two odd sheets lose η(2L−η) and there is no excess over (1). If η≥ℓ their loss after the excess-zero charge is at least η(L−η). In either case the saving is at least max(0,L−1/2)²: η≥max(0,L−1/2), and L−η≥d≥1/6≥L−1/2. For fixed L this bound increases with h. Indeed d′=−1 and K′ is 0 or −1/2. At fixed a in the interior of (1), the upper b-boundary W=(d−a/2)k_K with A=a/2 has derivative at least −1: the negative contribution from K′ is at most (1−k_K) since d−A≤K−A and |K′|≤1. For a<d the moving lower boundary d−a cancels this possible decrease. The remaining integration range has length at most d. The integrand vanishes at the moving upper endpoint. Thus the derivative of Z₄ is at least −d, whereas that of L²−d² is 2d. The piecewise smooth formula is continuous at the changes of regime.

At h=L−1/6, d=1/6 and K=min(L,5/12). The untrimmed old slice has width 3−2s from 5/4 to 17/12, and width 1/2 from 7/6 to 5/4. The full old EHPS area is 7/24. Integration gives 4P₀(c)+L²−d²−max(0,L−1/2)²=4·7/24. At fixed d the integrand and integration range in (1) increase with K, so the maximum is attained at K=5/12. Integrating (1) at K≥2d gives

    Z₄(K,d)=2K(K−d)log(K/(K−d))−2Kd+(3/2)d².

Substitution gives the stated upper bound θ*. No assumption that a numerical search found every return is used.

## A one-score lower construction

**PROVED ON PAPER.** Set c=31/24 so L=5/12, h=D=1/4, and let the positive parameters ε,η,u,β decrease to zero. Use C=L+u and the single score J=(C−a)[n/(C−a)]ᵏ. It can also be represented as a two-score maximum: for instance take t=1 and λ=1/4, making the second perspective smaller everywhere. On the zero tag take 0<a<1/3 and

    n > (1+β) h(C−a)/(C−a/2).

Two old endpoints cannot have a new middle: a coordinate wrap would force their combined level above 2c, and without a wrap the upper-left and right old endpoints required would have combined level above 11/6. All-new rows have ordinary doubled-base midpoints and equal endpoint tags, because both base coordinates vary in an interval of length at most 1/2. For a one-bit endpoint the old level is c+m−e/2 in the ordinary representatives, as follows by excluding shifts by an integer using 2/3<s_p<c. Thus e>2m. With h=D, this old level exceeds 7/6; the lower-old branch is empty. For the upper partner b_e<2b_m: at tag (1,0) the first coordinate wraps to >1/2 and the upper-right old polygon requires the other coordinate 1/2−b_m+b_e/2 to be <1/2. At tag (0,1) the second coordinate wraps, requiring b_m>b_e/2. In each case the wrap is necessary because the unwrapped sum is below the old range, and only the tagged coordinate can require one.

Writing v=e−2m≥0, this yields 2a_m−a_e≤L+v. Hence

    e(C−a_m)−m(C−a_e) ≥ m(C−L)+v(C−a_m−m) ≥ m·u,

so the endpoint-to-middle ratio for the underlying score n/(C−a) is at least 1+u/C. For a zero endpoint, the old point must be lower, hence a_m<a_e/2 and m<h. The defining inequality supplies a ratio at least 1+β. Therefore the ratio of the actual ranks exceeds (u/C)[1+min(β,u/C)]ᵏ. Take k sufficiently large at each fixed parameter choice. The bounded height assembly, old height estimate and integer transfer then apply exactly as in the [three-lift proof](Three-lift-planar-lower-bound.md). The grid height cap is O(q²) at side q, with the parameters fixed first.

By bounded convergence the zero sheet tends to the full region (1) at K=L=5/12. The old and one-bit areas tend to 7/24. Consequently for each positive tolerance a single bounded-height construction gives that tolerance in the leading integer coefficient. For the explicit finite example use ε=10⁻⁹, η=10⁻⁸, u=β=10⁻⁵ and k=2000000. Bernoulli in twenty blocks of 100000 gives (1+β)ᵏ≥2²⁰. The [rational certificate](../work/phase15_family_certificate.py) integrates an inner approximation with 100000 vertical strips, clips the old polygons exactly, and encloses the limiting expressions with rational logarithm and square-root bounds.

    python work/phase15_family_certificate.py
