# A synchronized increment normalized on a sparse coarse set

**PROVED ON PAPER.** Let R be a finite set of M integers. On R×{0,…,L−1} suppose each fibre Fᵢ⊂{0,…,L−1} has the same density δ>0. Assume that for every ordinary nonconstant coarse progression i+k=2j in R there are no u∈Fᵢ, v∈Fⱼ, w∈Fₖ with u+w=2v. This assumption holds for every sparse Cartesian grid obtained by restricting an integer progression-free set to a common fine progression: the coordinate map is affine and the distinct coarse rows represent distinct physical sites.

Choose a probability law Π on the ordered nonconstant progressions (i,j,k) in R, with marginals μ₀,μ₁,μ₂. All averages and concentrations in the theorem refer to this R, regardless of its diameter. Each of the following conditions supplies a parameter η.

* **Endpoint mixing.** For all real functions U,V on the two endpoints, suppose

      |EΠ U(i)V(k) − Eμ₀ U · Eμ₂ V| ≤ σ ‖U‖₂,μ₀ ‖V‖₂,μ₂.

  If σ≤δ²/32 take η=1/12.
* **Endpoint probability bound.** Suppose the endpoint joint law is bounded by B times the product of two reference laws ν₀,ν₂ on R, pointwise on R². Take η=1/[2(√B+2)]. In particular if μ₀ and μ₂ are independent one can take η=1/6.

Let K/M bound all one-site probabilities of the three marginals and, when used, the reference laws. If t=⌊ηδ²√L/100⌋≥1, a single fine-coordinate progression P of length between t and 2t satisfies

    |R′| ≥ η³δ⁴ M/(96K),       |Fᵢ∩P|/|P| > δ+ηδ²/12 for all i∈R′.     (1)

More precisely, the set R′ has mass at least η³δ⁴/96 under one of the indicated probability laws. The step of P is at most ⌈√L⌉. Neither the density gain nor the fine length uses the fraction of the ambient coarse interval occupied by R.

## Fourier inequality with weighted coarse progressions

**PROVED ON PAPER.** Take a prime p>2L, put λ=L/p, and regard the fine interval I as an ordinary subset of 𝔽ₚ. Write h=1_I, fᵢ=1_{Fᵢ}, gᵢ=fᵢ−δh, with Fourier coefficients normalized by p⁻¹. For any probability law ν on R put

    Gχ(ν) = (Eν |ĝᵢ(χ)|²)^(1/2),       Uχ(ν) = (Eν |f̂ᵢ(χ)|²)^(1/2).

Let m be the largest Gχ(ν) over nonzero frequencies and the listed one-site laws. For each ν, Parseval gives ΣUχ(ν)²=λδ and ΣGχ(ν)²=λδ(1−δ). Also ĝᵢ(0)=0, |f̂ᵢ|≤λδ and |ĝᵢ|≤2λδ.

Let Λ(f,g,h)=p⁻²Σ_{u+w=2v} f(u)g(w)h(v). All cross-fibre counts Λ(fᵢ,fₖ,fⱼ) are zero. Their baseline δ³Λ(h,h,h) is at least λ²δ³/2 because every ordered pair of endpoints in I of the same parity has its midpoint in I. The three remaining terms after multilinear expansion are

    Λ(gᵢ,fₖ,fⱼ),          δΛ(h,gₖ,fⱼ),          δ²Λ(h,h,gⱼ).

Applying Cauchy–Schwarz under Π bounds the sum over frequencies of the second term in absolute value by δm Σ|ĥ(χ)|U₂χ(μ₁)≤λδ√δ m. The third similarly costs at most λδ²m. These estimates use only the respective marginals and the bijection χ↦2χ.

For the first term, Cauchy–Schwarz yields, at each nonzero frequency χ, the upper bound

    (EΠ |ĝᵢ(χ)|² |f̂ₖ(χ)|²)^(1/2) U₂χ(μ₁).

Under the probability bound, the first factor is at most √B Gχ(ν₀)Uχ(ν₂). Summing gives at most √B λδm. Comparing all three bounds with the baseline implies m≥ληδ².

Under the mixing condition write G=Gχ(μ₀), U=Uχ(μ₂). The first factor is at most

    GU + √(2σ)λδ√(GU).

Indeed apply the mixing inequality to |ĝᵢ|² and |f̂ₖ|², bounding their L² norms by 2λδ G and λδ U. The first part costs λδm after summing. For the second part, Hölder with exponents 4,4,2 bounds Σ√(GU) U₂χ(μ₁) by λδ. Therefore

    λ²δ³/2 ≤ λm(δ+δ√δ+δ²)+√(2σ)λ²δ².

The stated upper threshold on σ again gives m≥ληδ². In either argument this is a common frequency detected after balancing every fibre against its actual interval.

## Passing to a new grid and repeating

**PROVED ON PAPER.** Set a=ηδ². Under a law attaining m at some χ, at least η²δ²/8 of its mass consists of fibres with |ĝᵢ(χ)|≥λa/2. Otherwise the bound |ĝᵢ|≤2λδ would contradict m≥λa.

By Dirichlet approximation there is a step d≤⌈√L⌉ with ‖dχ/p‖≤1/⌈√L⌉. Partition the fine interval into chunks of step d and lengths between t and 2t, separately on each residue class modulo d. Each such class has at least t points since t≤√L/100. The phase varies by at most 4πt/⌈√L⌉≤a/6 within a chunk. On each selected fibre, using its zero total imbalance, the total positive chunk imbalance divided by L is at least (a/2−a/6)/2=a/6. Chunks whose density is at most δ+a/12 contribute at most a/12 to that sum. Thus improving chunks occupy at least a/12 of the fine interval. Averaging over a single chunk chosen with probability proportional to length proves the marginal mass bound in (1). The K/M hypothesis converts that mass to cardinality.

Reindex P in increasing order. In each surviving fibre retain exactly ⌈(δ+a/12)|P|⌉ occupied sites, which is possible by (1). These fibres now have a common density of at least δ+a/12. They still satisfy the original AP condition in the new coordinates. The same theorem applies to this new grid whenever its coarse set admits a law of sufficient quality and its new fine length meets the threshold. Existence of such a new law is a separate question at each iteration.

## Measuring richness and concentration

**PROVED ON PAPER.** Let T count ordered nonconstant progressions in R and write κ=T/M². If T>0 the uniform law has endpoint probabilities for a pair bounded by (1/κ) times the product of two independent uniforms on R. Each one-site marginal is at most 1/(κM), since any fixed site at any one position has at most M completions. Thus one may always use B=K=1/κ and ν₀=ν₂ uniform. The actual three values M·maxᵣ μⱼ(r) are often smaller and can be computed separately. This criterion uses the internal progression count. If R has few such progressions, it contains an ordinary progression-free subset of size at least

    (1/2) min(M,√(M/κ)).

Indeed, retain each vertex with probability v=min(1,1/√(κM)), then delete at most one vertex for each retained progression. There are T/2 unordered progressions. The expected remaining size is at least vM−v³T/2≥vM/2. At T=0 the whole coarse set is progression-free.

**PROVED ON PAPER.** A more favorable law exists if disjoint E,F⊂R satisfy (E+F)/2⊂R as ordinary integers. Take independent uniform endpoints on E and F. Then B=1 and K≤M/min(|E|,|F|), because a fixed midpoint has at most min(|E|,|F|) representations. This remains true at arbitrarily small ambient density of R. The use of separate endpoint marginals allows both endpoint sets to be supported on the same parity, as required for integer midpoints.

**COMPUTED.** The [integer referee](../work/phase14_sparse_law_increment.py) constructs an AP-free grid with 18 coarse rows at ambient density 18/40000121. There are 114 ordered ordinary progressions. For their uniform law, the endpoint, midpoint and other endpoint maximum probabilities times M are 30/19,42/19,30/19. A separate law is a product of two four-site endpoint uniforms; a nonproduct perturbation has certified maximal correlation 1/3000000. The same nonzero frequency has interval-balanced magnitude greater than half the density in every fibre. Direct enumeration gives two successive refinements retaining all 18 rows, with densities 4/329, 4/235 and 1/47. The finite example demonstrates the refinements directly at lengths below the theorem's sufficient threshold. The general theorem permits losses in row count and length at every step and gives no new asymptotic bound on r₃.

    python work/phase14_sparse_law_increment.py
