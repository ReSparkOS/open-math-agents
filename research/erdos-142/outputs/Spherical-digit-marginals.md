# How many digits of a Behrend sphere can look independent?

**PROVED ON PAPER.** Take integers d≥24 and m≥2. There is a radius-squared R for which the sphere

    E = {x ∈ {0,…,m−1}ᵈ : Σ xᵢ² = R}

has at least mᵈ/(40m²√d) points. For a uniformly sampled point of E, **every set of t coordinates has a joint distribution within √(22t/d) of uniform on its mᵗ possible values**, in total variation. The same R works simultaneously for all 1≤t≤⌊d/2⌋ and the constant is independent of the digit alphabet size.

Taking m=2ᵈ and reading the digits in base 2m gives an integer set in [0,(2m)ᵈ) with density at least 2^(−3d)/(40√d). An integer midpoint equation decodes without carry, and strict convexity of the squared norm then forces the three points to be identical. Thus a progression-free set at this density can have every t=o(d) coordinate projection tending to product-uniform in total variation. The product distribution here uses the m consecutive **allowed** values in each base-2m digit. This yields a limitation on inference from digit marginals. No upper estimate for r₃ follows from it.

## An integer anti-concentration bound

**PROVED ON PAPER.** Let X₁,X₂,… be independent, uniform on {0,…,m−1}, and let Sⱼ=Σᵢ≤ⱼXᵢ². The largest atom of Sⱼ for j≥12 is at most 3000/(m²√j).

First count the solutions x,y∈{0,…,m−1}³ of |x|²=|y|². There are m³ pairs with x=y. Otherwise write x−y=g v with g>0, v a primitive signed integer vector and l=maxᵢ |vᵢ|. For given l there are at most (2l+1)³−(2l−1)³≤26l² choices of v and at most m/l choices of g. Once g,v are fixed, y satisfies v·y=−g|v|²/2. A nonintegral right side gives no solutions. Suppose |v₃|=l, after relabeling. Since gcd(v₁,v₂,l)=1, exactly l residue pairs modulo l solve the equation for y₁,y₂ modulo l. Each residue occurs at most ⌈m/l⌉ times in a coordinate interval, and y₃ is determined by y₁,y₂. Thus there are at most l⌈m/l⌉²≤4m²/l choices. Summing over l≤m gives an upper bound m³+104m⁴≤105m⁴.

Consequently the collision probability of S₃ is at most 105/m². Cauchy–Schwarz applied to the convolution of two copies of S₃ bounds the largest atom of S₆ by this same probability. It is also at most 1/m by conditioning on five coordinates. In particular this atom is at most 1/h, where h=max(m,⌊m²/105⌋) satisfies h≥2 and h≥m²/210.

**PROVED ON PAPER.** If n independent finite integer-valued random variables each have largest atom at most 1/h, their sum has largest atom at most 4/(h√n). For a proof, multiply a probability vector by h. This gives a point of the polytope of vectors with entries in [0,1] and sum h. Each vertex has only integral entries: two fractional entries permit a perturbation in opposite directions, and precisely one fractional entry cannot sum with integers to h. Thus each law is a mixture of uniforms on h-element subsets of the integers. Condition independently on the choices of these subsets. Increasingly index each subset by {0,…,h−1}. The tuples of indices giving any fixed sum form an antichain in the coordinate order.

The product of n chains of size h admits a partition into saturated symmetric chains, each meeting the middle rank. To construct it inductively, multiply each symmetric chain from the previous product by the next chain. In a rectangle of ranks {0,…,a}×{0,…,b}, peel the saturated path from (0,0) up to (0,b) and across to (a,b). The remaining rectangle {1,…,a}×{0,…,b−1} has complementary low and high ranks, and recursion finishes. This bounds every antichain by the middle coefficient of (1+z+⋯+z^(h−1))ⁿ.

To bound any coefficient divided by hⁿ, take g(u)=h⁻¹Σ₀≤ⱼ<ₕ exp(2πiju). Fourier inversion bounds the probability by the integral of |g(u)|ⁿ over [−1/2,1/2]. For |u|≤1/(2h), independent uniform digits U,U′ satisfy

    1−|g(u)|² = E[1−cos(2πu(U−U′))] ≥ 8u² E[(U−U′)²] ≥ h²u².

Here 1−cos x≥2x²/π² for |x|≤π and E[(U−U′)²]=(h²−1)/6. Thus the inner part of the integral is at most √(2π)/(h√n). On the rest, the geometric-sum formula gives |g(u)|≤1/(2h|u|). Its integral after raising to power n is at most 1/(h(n−1)) for n≥2. The sum of these bounds is at most 4/(h√n); n=1 follows directly. Apply this result to ⌊j/6⌋ independent copies of S₆. Adding the residual digits cannot increase peak mass, and ⌊j/6⌋≥j/12 for j≥12. This proves the stated 3000/(m²√j) bound.

## From the peak bound to a large shell

**PROVED ON PAPER.** Write H for Shannon entropy in natural logarithms. The peak bound implies H(Sⱼ)≥2 ln m + (ln j)/2 − ln 3000 for j≥12. Conversely

    H(S_d) ≤ 2 ln m + (ln d)/2 + 2.

Indeed, adding an independent continuous uniform variable on [−1/2,1/2] gives a density whose differential entropy is exactly H(S_d). Its variance is at most dm⁴+1/12. Comparing this density to the Gaussian of the same mean and variance by nonnegativity of relative entropy gives the upper bound (1/2)ln(2πe(dm⁴+1/12)), which implies the displayed estimate.

For j=⌊d/2⌋ the entropy difference H(S_d)−H(Sⱼ) is therefore at most 11. The increments H(Sₖ₊₁)−H(Sₖ) are nonincreasing: each increment is the information one fresh squared digit contributes to its sum with an independent Sₖ, and adding one more independent digit is a channel that can only decrease that information. The sum of the last t increments is at most its proportional share of the last d−j increments. Consequently

    I((X₁,…,Xₜ); S_d) = H(S_d)−H(S_{d−t}) ≤ 22t/d.

This mutual information is the mean, over radii, of the relative entropy of the conditional t-digit law from product-uniform. Use t₀=⌊d/2⌋. With probability at least 1/2 this relative entropy at t₀ is at most 44t₀/d. By Chebyshev, the chance that S_d lies more than 2m²√d from its mean is at most 1/4. The central interval contains at most 5m²√d integer radii, so the total probability there of radii with mass smaller than 1/(40m²√d) is at most 1/8. Some radius therefore has the required mass and the bound at t₀ simultaneously.

On this fixed shell the digits are exchangeable. Write Dₛ=s ln m−H(X₁,…,Xₛ | S_d=R) for the relative entropy of its s-coordinate marginal. Its increments are nondecreasing: conditioning on an additional coordinate decreases conditional entropy, and exchangeability lets us remove the first coordinate to compare successive increments. Since D₀=0, we have Dₜ/t≤Dₜ₀/t₀≤44/d whenever 1≤t≤t₀. Pinsker's inequality now gives the simultaneous total variation bound for every t and every choice of its coordinates.

**COMPUTED.** The [integer checker](../work/phase11_entropy_concentration.py) counts the three-square collisions in two independent ways, constructs the symmetric-chain partitions, and verifies the sum-concentration coefficient bound in sample cases. The [shell checker](../work/phase11_entropy_spheres.py) computes a two-coordinate marginal of a large explicit sphere exactly.

    python work/phase11_entropy_concentration.py
    python work/phase11_entropy_spheres.py
