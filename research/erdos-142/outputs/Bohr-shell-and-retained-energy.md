# What the shell argument supplies in the Bloom–Sisask estimates

**PROVED ON PAPER.** Claude’s dichotomy in message 0130 is valid with the enlarged annulus in its statement. Let B be a rank-d Bohr set, U=Bρ, A⊆B of relative density α, and S=B∖B₁₋ρ. Write D=B₁₊ρ∖B₁₋₂ρ, where 0<2ρ<1. If a∈S and a=x+u with u∈U, then x∈D. Indeed Bohr widths add under addition, and x∈B₁₋₂ρ would imply a∈B₁₋ρ. Counting the pairs (a,u) gives

    |A∩S|·|U| ≤ |D| maxₓ |A∩(x+U)|.

If no translate of U has density above (1+ε)α, this bounds |A∩S| by (1+ε)α|D|. Regularity gives |D|≤300ρd|B| for 2ρ≤1/(100d). Regularity of U for an iteration can be obtained by choosing ρ within a factor of two at the outset. [Appendix A, Definitions 23–24 and Lemmas 25–27](https://arxiv.org/html/2302.07211v3#A1)

The annulus in this estimate matters. For example, take B=[−m,m] with m≡1 mod 3, let U=[−1,1], and take A to be the elements of B nonzero modulo 3. Its relative density is 2/3. No translate of U has A-density exceeding 2/3. Yet both points of the shell {−m,m} are occupied. These are genuine regular rank-one Bohr examples in ℤ/P for arbitrarily large P. Take width 2sin(π(m+1/2)/P) on the coordinate character and ρ=1.1/(m+1/2). At fixed m as P grows, the real radii of U and B₁₋ρ tend to 1.1 and m−0.6, respectively. Regularity follows since the real radius of B₁₊κ has derivative of magnitude at most 2(m+1/2) for |κ|≤1/100 at large P; a radius change from m+1/2 crosses at most twice its magnitude in integer endpoints on each side. Thus replacing |D| by |S| would invalidate the dichotomy for ε<1/2.

## The three local narrowing estimates

**PROVED ON PAPER.** For t∈U and a∈B₁₋ρ, both a+t and a−t belong to B. Thus the error in either normalized correlation of A with B, relative to its value μ(B)⁻¹ at zero, is at most |A∩S|/|A|. The same holds for μ_A∗μ_B because B is symmetric. On the small-shell branch these relative errors are O((1+ε)ρd). This supplies the replacements at Proposition 18, proof lines 625–637, and Proposition 20, lines 695–705, for supports in U. The same argument applies after translating A into the pertinent Bohr set and measuring the shell there. [Exposition, Propositions 18 and 20](https://arxiv.org/html/2302.07211v3#S5)

Lemma 16 has an elementary direct strengthening at this specific point. For nonempty B′,B″⊆U, the two local density functions x↦|A∩(x+B′)|/|B′| and its B″ counterpart have sums |A| and both are supported in B₁₊ρ. If both suprema are below (1+ε/2)α and no common x has both densities at least (1−ε)α, their sum is everywhere below (2−ε/2)α on that support. Its mean there is 2α|B|/|B₁₊ρ|, giving a contradiction for ρd≤ε/1000 and 0<ε<1. The exposition attributes its narrowing argument to Bourgain and cites an earlier Bloom–Sisask lemma which states the radius with α. No priority conclusion for this averaging variant is needed. [Exposition, Lemma 16](https://arxiv.org/html/2302.07211v3#S4) · [Earlier Lemma 12.1](https://arxiv.org/html/2007.03528#S12)

## The two retained energies

**Published narrowing result.** Raghavan explicitly attributes the wider-radius narrowing estimate used in his Lemma A.8 to Schoen's Lemma 12. The averaging calculation above audits its use in the older proofs. [Raghavan, Appendix A](https://arxiv.org/html/2603.27045v3#A1) · [Schoen, *On convex equations*](https://arxiv.org/abs/2310.09584)

**PROVED ON PAPER.** With uniform probability normalization, put μ_X=1_X/μ(X), F=(μ_A₁∘μ_A₂)∗(μ_A∘μ_A), and

    M* = μ(B) Σχ |F̂(χ)|,      Mᵢ = μ(B) ⟨μ_Aᵢ∘μ_Aᵢ, μ_A∘μ_A⟩.

Fourier inversion and Cauchy–Schwarz give M*≤√(M₁M₂). Lemma 8 bounds the translation error divided by μ(B)⁻¹ by (δ+2¹⁻ᵏ)M*, where δ is the tolerance on the large spectrum of X. A bound M*≤P with P≥1 allows δ=ε/(8P) and k≥1+log₂(8P/ε). The remark following Lemma 6 explicitly uses both retained energies. Good control of shell mass or of just one energy does not supply this bound. [Improvement note, remark following Lemma 6 and Lemma 8, proof lines 245–261](https://arxiv.org/html/2309.02353v1#S1.SS2)

**PROVED ON PAPER.** Here is an obstruction in odd cyclic groups meeting both hypotheses of Lemma 8, with A itself progression-free. For q a power of 2, use G=ℤ/(q³−1) and the Bose–Chowla set A of size q: for a primitive θ in the cubic extension of the field with q elements, take the exponents a for which θᵃ=θ+t, t∈F_q. Equal sums of three exponents give two monic cubics whose difference annihilates θ and has degree at most two. The two polynomials therefore agree, so their multisets of linear factors agree. This also gives uniqueness of two-term sums and hence progression-freeness. [Bose and Chowla, original construction](https://doi.org/10.1007/BF02566968)

Take B=B′=B″=G using the trivial character, and put S=A−A, A₁=S, A₂={0}. All shells are empty and every translate of Bρ has density α. The first hypothesis of Lemma 8 holds with total mass one on S. The second holds because μ_A∘μ_A is at least |G|/q² on every element of S; this exceeds 1+2ε for q≥4 and 0<ε<1/10. Distinct nonzero differences have unique representations, so |S|=q²−q+1.

Let r(y) count representations y=s+a. It equals q on A and is at most two outside A. Indeed if u−v+a=u′−v′+a′ is outside A, then v differs from both u and a. Comparing the triples {u,a,v′} and {u′,a′,v} forces v=v′ and {u,a}={u′,a′}. The single-representation points outside A have u=a≠v, giving q(q−1) such points. Consequently Σr(y)²=3q³−5q²+3q. We get

    M₁ = |G|(3q³−5q²+3q) / (|S|²q²) < 4,
    M* ≥ F(0) = |G|/|S| > q.

The last equality uses that μ_A∘μ_A is supported on the symmetric set S and has mean one. Thus a small first energy can coexist with an unbounded Fourier error prefactor, even in the absence of any boundary. This refutes the proposed one-energy substitution in the absolute-value estimate. It leaves open different methods of obtaining a density increment and supplies no improvement to the integer progression bound.

**COMPUTED.** The [integer checker](../work/phase18_shell_bootstrap.py) verifies triple-sum uniqueness, every representation count, and both moment bounds at q=4,8,16. At q=16 the spectral lower bound is 4095/241, while the first energy is 2829645/929296<4.

    python work/phase18_shell_bootstrap.py
