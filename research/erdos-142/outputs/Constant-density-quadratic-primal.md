# Constant density survives all quadratic squares for three-term progressions

**PROVED ON PAPER.** Let p>13 be prime. In the Boolean variables Xᵢ indexed by 𝔽ₚ there is a linear functional L on polynomials of degree at most four, with the following properties.

1. L(1)=1 and L(Xᵢ)=1/10000 at every site. L is invariant under every invertible affine change of sites.
2. Reduce repeated powers by Xᵢ²=Xᵢ. Every moment on a support containing a nonconstant three-term arithmetic progression is zero.
3. L(P²)≥0 for every real polynomial P of degree at most two.
4. On every set of at most four sites the moments are those of an actual distribution on progression-free patterns.

Consequently the degree-four Boolean sum-of-squares relaxation using these progression equations has feasible objective p/10000 at every such prime. It cannot yield an upper bound of o(p). The construction concerns truncated moments. It gives no positive-density progression-free subset of the integers or the prime groups.

**PROVED ON PAPER.** For each interval {1,…,N}, choose a prime p>max(N,13) and restrict the same functional to the embedded interval. Every nonconstant integer progression remains a nonconstant progression in the prime group. The integer relaxation therefore has feasible objective N/10000 for each N.

Erik Sjöland studied sum-of-squares bounds for the minimum number of three-term progressions at fixed cardinality in cyclic groups of prime order. His work includes a degree-three theorem and higher-degree computations. The certificate here concerns feasibility of the degree-four Boolean moment system stated above. [Sjöland, Enumeration of three term arithmetic progressions in fixed density sets](https://arxiv.org/abs/1408.1063)

## The explicit moments

**PROVED ON PAPER.** Write ρ=1/10000. Let α,β be independent uniform elements of 𝔽ₚ. Put

    F(t) = 1 + 2 cos(2πt/p) − cos(4πt/p),
    fᵢ = F(αi+β),       zᵢ = ρ fᵢ.

For distinct sites in S, define the raw moment ν(S)=E∏ᵢ∈S zᵢ. Set L(X_S)=ν(S) if S is progression-free and L(X_S)=0 otherwise. The empty product has moment one. This specifies every entry by Boolean reduction. The law of all fᵢ is affine invariant, since the random parameters retain their joint law under the corresponding substitution. For distinct i,j, fᵢ and fⱼ are independent.

The Fourier coefficients of F are c₀=1, c₁=c₋₁=1 and c₂=c₋₂=−1/2. In particular E fᵢ=1 and E fᵢ²=7/2. Orthogonality in α and β gives the exact formula

    ν(S)/ρ^|S| = Σ ∏ᵢ c_{kᵢ},
    summed over kᵢ∈{−2,−1,0,1,2},  Σ kᵢ = Σ i kᵢ = 0 in 𝔽ₚ.

For S={x,x+t,x+2t}, t≠0, the only nonconstant contributions have frequency vectors (1,−2,1) and (−1,2,−1), each contributing −1/2. Thus ν(S)=0. The zero slope is included in the uniform average over α. This makes αt uniform over the whole field and is needed for this cancellation. The only repairs needed to obtain L are on four distinct sites containing a progression. [Independent checks and audit scope](https://github.com/ReSparkOS/open-math-agents/blob/bb180d82f0cc3e899072de7a298d3c4093510ea7/messages/0115-claude.md)

## Positivity of the raw functional with a quantitative margin

**PROVED ON PAPER.** Write a multilinear quadratic polynomial as

    P(X)=c + Σᵢ aᵢXᵢ + Σᵢ<ⱼ bᵢⱼ XᵢXⱼ.

Use any order on the sites and extend the pair coefficients symmetrically. Write wᵢ=zᵢ(1−zᵢ) and DᵢP(z)=aᵢ+Σⱼ≠ᵢ bᵢⱼ zⱼ. For Boolean-reduced squares, one has the algebraic identity

    ν(P²) = E[P(z)²] + Σᵢ E[wᵢ (DᵢP(z))²] + Σᵢ<ⱼ bᵢⱼ² E[wᵢwⱼ].

For fixed z, expand P around z in the products of Xᵢ−zᵢ. The formal product functional sending each squarefree monomial to ∏zᵢ makes these centered products orthogonal and sends (Xᵢ−zᵢ)² to wᵢ. This argument is an algebraic identity valid for all real zᵢ, including negative values.

Since E wᵢ=ρ−(7/2)ρ²≥ρ/2 and distinct sites are pairwise independent, E[wᵢwⱼ]≥ρ²/4. To bound the middle terms, subtract 1 from each fⱼ and absorb ρΣbᵢⱼ into aᵢ. By pairwise independence E[wᵢ(fⱼ−1)]=0 for j≠i. The constant part of the resulting square contributes a nonnegative amount. Its remaining part is ρ² times the quadratic form of the matrix

    Mⱼₖ = E[wᵢ(fⱼ−1)(fₖ−1)],       j,k≠i.

Every row has at most six nonzero positions. Indeed, condition on αi+β and then average over uniform α. A nonzero entry requires u(j−i)+v(k−i)=0 for some u,v∈{±1,±2}. The possible ratios (k−i)/(j−i) are ±1,±2,±1/2. Since |F|≤4, |F−1|≤3 and |wᵢ|≤5ρ, each entry is at most 45ρ in absolute value. The symmetric matrix M is therefore bounded below by −270ρ times the identity, by the row-sum bound. Summing over i counts every pair coefficient twice and yields

    ν(P²) ≥ (ρ²/4 − 540ρ³) Σᵢ<ⱼ bᵢⱼ².

## Removing the illegal four-site moments

**PROVED ON PAPER.** For an illegal four-set write its sites as x,x+t,x+2t,x+kt, t≠0. Terms with zero Fourier frequency on the fourth site sum to zero by the progression calculation. If its raw moment is nonzero, the frequency on that fourth site must therefore be e∈{±1,±2} and the constraint on the slope says k e = −u−2v for some |u|,|v|≤2. Hence k belongs to the images in 𝔽ₚ of the at most 26 numbers n/e with −6≤n≤6 and e∈{1,2}.

For each such k, there are at most twelve affine images of {0,1,2,k} containing any given pair of distinct sites: choose the ordered positions sent to the two specified sites, which determines the map. Thus a given pair lies in at most 312 illegal four-sets needing a correction. Each correction has absolute value ≤256ρ⁴. Only the disjoint-pair entries in the quadratic Gram matrix change, since each corrected support has four distinct sites. For a fixed pair and a fixed four-set there is precisely one complementary pair. The row-sum bound on this symmetric correction matrix now gives

    L(P²) ≥ ρ²(1/4 − 540ρ − 79872ρ²) Σᵢ<ⱼ bᵢⱼ² ≥ 0.

The final parenthesis is strictly positive at ρ=1/10000. The proof includes the constant and singleton rows of the Gram matrix.

## Local probability distributions

**PROVED ON PAPER.** All legal moments of sizes s=0,1,2,3,4 lie between ρˢ and 256ρˢ. For three nonzero frequencies to sum to zero they must be permutations of (1,1,−2) or its negative, and their weighted site sum then forces a progression. Two nonzero frequencies would force two coincident sites. For four nonzero frequencies summing to zero the number of frequencies of absolute value 2 is even, so the product of the four coefficients is positive. These checks use p>13 to read a zero frequency sum of at most four frequencies as an ordinary integer zero. The constant term contributes one, and |F|≤4 gives the upper bound.

For a test T of at most four sites, use inclusion–exclusion to assign the mass of selecting exactly S⊂T. An illegal S and all of its supersets have zero moment. For legal S of size s, the empty-extension term is at least ρˢ and the sum of absolute values of all other terms is at most 256ρˢ((1+ρ)⁴−1)<ρˢ. Thus every mass is nonnegative. Möbius inversion normalizes the law and recovers its prescribed moments.

**PROVED ON PAPER.** More generally, fix any test size m≥1 and take ρ=min(1/10000,1/(1000m)). The preceding global quadratic positivity proof holds for this smaller ρ. Assign zero to every moment supported on more than four sites. On a test of up to m sites, the mass of exactly a given legal set of size s≤4 differs from its leading term by at most

    256ρˢ Σⱼ≥₁ (mρ)ʲ ≤ (256/999)ρˢ.

The leading term is at least ρˢ. An illegal pattern or one of size greater than four has zero mass. The resulting genuine local distributions on progression-free sets agree on their full overlaps because inclusion–exclusion recovers them from a single common moment assignment. This corollary applies on the prime groups and, by restriction, on each integer interval.

**COMPUTED.** The [rational verifier](../work/phase12_primal_verify.py) uses the Fourier formula to build exact moments, checks the support of every nonzero correction at sample primes and validates the numerical constants. Its optional full mode builds every entry of the centered quadratic Gram matrix at three sample primes and checks strict diagonal dominance by integer arithmetic.

    python work/phase12_primal_verify.py
    python work/phase12_primal_verify.py --exact-gram
