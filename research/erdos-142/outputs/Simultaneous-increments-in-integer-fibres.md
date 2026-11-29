# One common step for density increments in many integer residue classes

**PROVED ON PAPER.** Let A⊂{0,…,qL−1} be free of nonconstant three-term progressions, with density δ>0, where q≥7 is odd. If t=⌊δ²√L/4000⌋≥1, at least one of the following holds.

* Some residue class modulo q has density at least δ+δ²/10000 in its length-L progression.
* There is a single step qs, 1≤s≤⌈√L⌉, such that at least qδ²/76800 **different residue classes** each contain a progression with this step, length between t and 2t, and density at least δ+δ²/10000. Moreover there is **one fixed fine-coordinate progression P**, including its starting point, which works in at least qδ⁴/48000000 residues simultaneously.

All increments refer to the density in the original integer interval. The second conclusion gives a Cartesian subset R+qP with a density gain on every row and a quantified lower bound on |R|. Its coarse set R can be sparse.

## Cross-fibre progression counts with the actual interval envelope

**PROVED ON PAPER.** Put I={0,…,L−1}, Fᵢ={u∈I:qu+i∈A}, and δᵢ=|Fᵢ|/L. Embed I into 𝔽ₚ for any prime p>2L, put λ=L/p, h=1_I, fᵢ=1_{Fᵢ} and gᵢ=fᵢ−δᵢh. Use normalized Fourier coefficients ĝ(χ)=p⁻¹Σₓg(x)exp(−2πiχx/p). Thus ĝᵢ(0)=0. For different indices i,k∈{0,…,q−1} let j represent (i+k)/2 modulo q and c=(i+k−2j)/q∈{−1,0,1}. The cross count with u+w+c=2v, u∈Fᵢ, w∈Fₖ, v∈Fⱼ, is zero even modulo p. Indeed the difference of the two integer sides has absolute value at most 2L−1, and a solution would give a nonconstant progression in A with these three residues.

Let G be any subset of the residue classes, D=maxᵢ δᵢ and

    m = max_{χ≠0} (Eᵢ 1_{i∈G}|ĝᵢ(χ)|²)^(1/2),
    R = E_{i,k} 1_{i≠k; i,j,k∈G} δᵢ δₖ δⱼ.

The following common-frequency inequality holds for every G and every L≥2:

    m ≥ λ(1−L⁻²) R / [2(δ+D√δ+D²)].                         (1)

To prove it, write Λ_c(u,v,w)=p⁻²Σ_{x+y+c=2z}u(x)v(y)w(z), where u,v,w in this definition denote functions. In the full interval Λ_c(h,h,h)≥(L²−1)/(2p²) for each possible c. At c=0, all pairs with equal parity qualify; at c=±1, all pairs of opposite parity qualify including the extreme endpoints.

Expand each zero count Λ_c(fᵢ,fₖ,fⱼ) around the interval baseline. Besides δᵢδₖδⱼΛ_c(h,h,h) the three terms are

    Λ_c(gᵢ,fₖ,fⱼ),       δᵢΛ_c(h,gₖ,fⱼ),       δᵢδₖΛ_c(h,h,gⱼ).

The carry contributes a unit-modulus Fourier multiplier. Put Hχ=|ĥ(χ)| and Uχ=(Eᵢ|f̂ᵢ(χ)|²)^(1/2). In the first term, at a fixed frequency, drop the index constraints after taking absolute values, retaining i∈G. Cauchy–Schwarz bounds the resulting average by m Uχ U₂χ: i,k are independent and j is uniform. The second term likewise costs at most D Hχ m U₂χ, and the third costs at most D² Hχ² m, retaining k∈G and j∈G respectively in their balanced factors. Parseval gives ΣUχ²=λδ and ΣHχ²=λ, and doubling permutes frequencies. Summing these estimates proves (1).

**PROVED ON PAPER.** A separate energy identity requires no choice of a good index set. With αᵢ=|Fᵢ|/p and βχ=Eᵢ|f̂ᵢ(χ)|², it is

    Σ_{χ≠0} βχ² ≥ E_{i,k} 1_{i≠k} αᵢ²αₖ² αⱼ/(1−αⱼ).       (2)

Indeed, the normalized convolution fᵢ*fₖ has mean αᵢαₖ and vanishes on a translate of 2Fⱼ. Its mean square is at least (αᵢαₖ)²/(1−αⱼ) by Cauchy–Schwarz. Subtract its squared mean, apply Parseval, then sum the bound over i≠k. Restoring i=k on the nonnegative Fourier side factorizes the independent index averages. Inequality (1) removes contributions caused by the interval support when detecting a fine-scale frequency.

## Extracting simultaneous density gains

**PROVED ON PAPER.** Suppose D<δ+σ with σ=δ²/10000. Set G={i:δᵢ≥δ−8σ}. Its density among indices is at least 8/9, by comparing the deficit outside G with the maximum surplus σ. Since i,k,j are each uniform, the chance that all three lie in G and i≠k is at least 1−3/9−1/7>1/2. On that event every density is ≥9δ/10. Also D≤2δ, δ≤1, and 1−L⁻²≥3/4. Substitution in (1) yields m≥λδ²/60.

Choose a frequency attaining m. Since |ĝᵢ|≤2λδᵢ≤4λδ, at least a δ²/76800 fraction of all indices belong to G and have |ĝᵢ(χ)|≥λδ²/120. This follows by bounding the contribution to m² from all other indices by (λδ²/120)².

Write Q=⌈√L⌉. Dirichlet's pigeonhole bound gives an s∈{1,…,Q} with distance from sχ/p to the nearest integer at most 1/Q. In I partition each residue class modulo s into consecutive chunks with sizes between t and 2t. The shortest class has at least ⌊L/Q⌋≥t elements: Q≤√L+1 and t≤√L/4000. Any integer length ≥t partitions into lengths between t and 2t by merging a final remainder. Across each chunk the exponential phase changes by at most 4πt/Q≤(4π/4000)δ² in absolute distance.

For each of the selected fibres the Fourier sum before normalization has modulus ≥Lδ²/120. Replace the phase on each chunk by its first value, using |gᵢ|≤1. The sum of the absolute chunk imbalances is at least Lδ²(1/120−4π/4000). All chunk imbalances sum to zero. Some chunk therefore has density at least

    δᵢ+(δ²/2)(1/120−4π/4000) > δ+δ²/10000,

where δᵢ≥δ−8σ was used. Returning to the physical sites multiplies the common step by q. This establishes the stated integer result.

## A single common fine progression and coarse rectangles

**PROVED ON PAPER.** For each selected fibre, its total positive chunk imbalance divided by L is at least δ²/400, since 4π/4000≤1/300. Chunks with actual density at most δ+σ contribute at most (δ+σ−δᵢ)₊≤9σ to this normalized sum. All remaining chunks have surplus at most one. They must therefore occupy at least (1/400−9/10000)δ²=δ²/625 of the fine sites. Choose a single chunk at random with probability proportional to length in the common partition. It improves the density on an expected fraction at least (δ²/76800)(δ²/625) of all q fibres. Some fixed chunk P achieves this. Its set R of improved residues satisfies |R|≥qδ⁴/48000000, and every row i+qP for i∈R has density greater than δ+σ.

For any 1≤h≤q, partition {0,…,q−1} into intervals with lengths between h and 2h. Some such ordinary interval has R-density at least |R|/q. A further coarse progression entirely inside R gives an ordinary rank-two grid with increased density. Every pair in R already gives a two-row grid. For longer coarse progressions a finite sufficient condition is

    |R| > ⌊q/H⌋ r_ℓ(H)+(q mod H),       ℓ≤H≤q,

where r_ℓ(H) is the largest size avoiding a nonconstant ℓ-term progression in an interval of length H. Partition into consecutive H-site blocks and a terminal remainder to prove the condition. The resulting coarse progression C lies inside one of those blocks; the whole grid C+qP has density greater than δ+σ. The cardinality bound on R alone need not meet this additional condition at the target density.

**COMPUTED.** A 63-site progression-free subset of {0,…,370} has density 9/53 in every residue modulo seven. At frequency 2 in 𝔽₁₀₇, all seven interval-balanced real Fourier coefficients, normalized by L=53, have absolute value greater than 1/30 by rational cosine bounds. All seven residues contain length-10 progressions with the common physical step 28. On the **same** fine progression P={32,34,…,50}, the seven row counts are 3,3,3,3,3,4,2. Every row improves, and the 70-site grid {0,…,6}+7P has exact density 3/10. The [exact arithmetic referee](../work/phase13_common_fibre_increment.py) also counts all three carry cases and checks (2) by integer convolutions.

    python work/phase13_common_fibre_increment.py
