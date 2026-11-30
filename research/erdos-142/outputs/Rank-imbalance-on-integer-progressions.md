# Which progressions survive a restriction on their ranks?

**PROVED ON PAPER.** List an integer set in increasing order as a₀<a₁<⋯. A physical progression aᵢ+aₖ=2aⱼ, with i<j<k, has rank imbalance |i+k−2j|. An absolute tolerance H allows us to detect only rows of imbalance at most H. The following gives the maximum density of a set escaping every such test, to within an absolute constant, simultaneously over all positions and lengths.

Let R_H(N) be the greatest size of a subset of [0,N) escaping those tests. Let m=H+1 and K(m) be the least integer K such that [0,K) contains a progression-free set of size m. Then

    m/[M₀(2K(m)−1)] ≤ lim R_H(N)/N ≤ m/K(m),

where M₀ is an absolute integer. The limit as N→∞ exists because restriction to a subinterval shifts all surviving ranks by one common offset, hence R_H is subadditive. The upper bound follows by partitioning the ordered points into disjoint blocks of m consecutive points. Each full block is progression-free and occupies an interval of at least K(m) integers.

For the lower bound take the bounded positive integer word w in §5 of Jeffrey Shallit's November 2026 preprint. Its adjacent blocks of equal nonzero length always have different sums. Its letters are at most M₀=2⁴³(3⁹+1) by §4. Write Tⱼ for its increasing prefix sums, including zero. Whenever Tᵢ+Tₖ=2Tⱼ, i<j<k, the integer i+k−2j is nonzero. This step invokes Shallit's theorem. [Construction and proof](https://arxiv.org/html/2611.24441v1#S5)

Choose an m-point progression-free alphabet P⊂[0,K(m)) and put B=2K(m)−1. Form the ordered blocks BTⱼ+P. Any physical progression has equal low letters: reducing its midpoint equation modulo B gives an integer of magnitude at most 2K(m)−2, hence zero, and P is progression-free. Consequently every proper physical progression comes from a unique coarse progression and a common low letter. Its full rank imbalance is a **nonzero multiple of m**. Every complete block contributes m points. The lower gap bound Tⱼ₊₁−Tⱼ≥1 separates the blocks, while the upper gap bound M₀ guarantees at least ⌈⌊N/B⌋/M₀⌉ full blocks in [0,N). This proves the lower estimate.

**PROVED ON PAPER.** In particular if H=H(N)=N^{o(1)}, there are sets escaping *all* of these rank tests with size at least N exp(−O(1+√log(H+1))). Indeed the Behrend-type lower bound for r₃ implies K(m)≤m exp(O(√log m)) for m≥2. This follows by substituting an interval of that length in the lower bound and choosing a sufficiently large absolute constant. The resulting examples exceed N exp(−c√log N) for every fixed c>0 and all sufficiently large N. They contain N^{2−o(1)} ordinary increasing progressions. The coarse prefix sums have positive density in every sufficiently long initial interval, so ordinary Varnavides averaging gives ≫_{M₀} X² increasing progressions up to X. Each supplies m separate physical rows in the complete blocks, with X=⌊N/B⌋. The proof of averaging is also given below. [Integer lower bound used for K](https://arxiv.org/html/2406.12290v1#S1)

## Relative rank imbalance at positive density

**PROVED ON PAPER.** There is a positive result if the tolerance scales with the number of intervening points. Fix 0<α,ε≤1 and take an integer M≥3 with r₃(M)≤αM/4. For any A⊂[0,N) of size αN consider the disjoint ranges of physical differences

    D ≤ d < 2MD,     D=(2M)ʲ, j≥0,    8MD≤αN.

Except for at most 393216 M¹¹/ε² ranges, the increasing progressions of A satisfying |i+k−2j|≤ε(k−i) have total weight at least αN/(32M³) in each range, each row of physical step d receiving weight 1/d. Such M exists by Roth's theorem. The threshold and exceptional count depend on density. This proposition alone does not strengthen the arbitrary-set upper bound for r₃.

Write F(x)=|A∩(−∞,x]|. Discrete Plancherel gives an estimate for the cumulative counts over *all* integer scales,

    Σ_{d≥1} d⁻³ Σ_{x∈ℤ} |F(x+d)+F(x−d)−2F(x)|² ≤ 12|A|.

Indeed the second difference is the difference of two length-d interval sums of 1_A, so its squared Fourier multiplier is 4 sin⁴(πdξ)/sin²(πξ), with continuous value zero at integers. Put u=|sin(πξ)|. Bounding |sin(πdξ)| by min(du,1), the sum up to d≤1/u contributes at most 4u²Σd≤4. With p=⌊1/u⌋≥1/(2u), the tail contributes at most 4u⁻²∫ₚ^∞t⁻³dt≤8. Plancherel for the finitely supported interval sums and monotone convergence prove the estimate. On a physical progression the second difference is exactly i+k−2j.

For each allowed scale use all length-M progressions of ambient integers with steps s∈[D,2D), counting all possible starts inside [0,N). Each occupied site outside the two boundary strips of width 2MD occurs at each of M offsets for every s. At least αN/2 occupied points remain after removing the strips. There are at most ND ambient progressions, so at least αND/4 have more than r₃(M) occupied sites, by counting incidences. Each of those contains a true row of step d∈[D,2MD). A row is counted at most M² times: choose the rank step within the ambient progression (this fixes s), then the offset of its first point. Thus all rows in this range have total weight at least αN/(8M³). The same count with D of size proportional to N for fixed α and M proves the Varnavides assertion above.

Set τ=1/(32M⁴). At each occupied center the number of steps in the range with k−i<τd is at most 2MτD, since the right endpoint has rank at distance less than 2MτD. Their total weight over all centers is at most 2MταN=αN/(16M³). In a range with relatively balanced weight less than αN/(32M³), rows of weight at least αN/(32M³) must therefore have |i+k−2j|>ετd. All such rows in all ranges together have weight at most 12αN/(ετ)² by the square estimate. Division gives the claimed bound.

**COMPUTED.** A finite independent example uses high coordinates 0,1,3,6, whose sole physical progression has rank imbalance one. For each m=3,…,8, the checker finds a shortest cap alphabet by exhaustive enumeration, constructs the blocks, verifies all physical triples, and realizes imbalance exactly m. On [0,24), exact maxima for H=0,1,2,24 are respectively 13,12,10,10. These finite examples are independent of the infinite-word input. [Exact checker](../work/phase20_rank_imbalance.py)
