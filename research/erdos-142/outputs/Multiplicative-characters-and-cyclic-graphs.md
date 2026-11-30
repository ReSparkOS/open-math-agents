# Multiplicative character labels and progression-free cyclic graphs

**PROVED ON PAPER.** Let q be an odd prime and H a subgroup of F_q^× of index m. Suppose a function is constant on each multiplicative coset of H. If m≥2 and q≥m⁴, its full graph contains a proper three-term arithmetic progression. More generally, when H contains a k-term progression, a domain D retained after arbitrary deletions can support a progression-free graph only if

    |D ∩ aH| / |H| ≤ r₃(k)/k           for every nonzero a.

Here r₃(k) is the maximum size of a progression-free subset of k consecutive integers. Both assertions use monochromatic input progressions, so they hold for any output abelian group. If a coset uses at most s labels, applying the same counting argument to each color gives s·r₃(k)/k as the upper bound on its retained fraction.

For single-character constructions at log₂ q = (λ+o(1))(log₂ p)² with λ>0 and m≤p, k can grow proportionally to log p. Consequently the fraction of inputs retained by any such graph tends to zero. This does not quantify a fixed-power loss in p, which would be needed to exclude retention p^(-o(1)). The 17-site example corresponds to q=17 and m=4. [Exact finite extremizer](Cyclic-output-graph-obstructions.md)

**Prior results.** Chang's Proposition 2 obtains k-term progressions in large multiplicative subgroups by the same Weil-bound method. Her Theorem 1 already gives proper r-term progressions in every positive-proportion subset of a subgroup of size greater than q^(1−κ(r)) for fixed r and sufficiently large q. Thus her theorem applies directly to the qualitative conclusion about deletions in one coset here. The estimates below keep the constants explicit as k grows and also treat several translated characters. [Chang, *Arithmetic progressions in multiplicative groups of finite fields*, Theorem 1 and Proposition 2](https://arxiv.org/pdf/1608.05449)

## Exact three-term estimate

**PROVED ON PAPER.** Let N be the number of nonzero t for which 1−t and 1+t both lie in H. Let χ have exact order m with kernel H, and extend every character, **including the trivial one**, by zero at zero. Expand the two indicators as averages of the m character powers. Substitution u=(1−t)/2 turns each sum into a Jacobi sum times a unit complex number. The all-trivial contribution is q−2. Each of the 2(m−1) terms with one trivial character has absolute value 1. Of the remaining terms, m−1 have trivial product and absolute value 1. The (m−1)(m−2) others have absolute value √q. Removing t=0 costs exactly m² before dividing. The triangle inequality gives

    m² N ≥ q + 1 − 3m − m² − (m−1)(m−2)√q.

This is positive whenever √q≥m² and m≥2. Indeed q−(m−1)(m−2)√q ≥ m²(3m−2), and 3m³−3m²−3m+1>0. For m=1 and q≥5 the assertion follows directly from H=F_q^×. [Weil, *Numbers of solutions of equations in finite fields*](https://doi.org/10.1090/S0002-9904-1949-09219-4)

## A k-term estimate uniform in k

**PROVED ON PAPER.** Put l=k−1 with 3≤k≤q. Write Nₖ for the number of nonzero t such that 1,1+t,…,1+lt all belong to H. Then

    mˡ Nₖ ≥ q − l m^(l−1) − mˡ − (l(m−1)m^(l−1) − mˡ + 1)√q.     (1)

The l affine factors 1+jt have distinct roots. Expand all l indicators. The all-trivial term is q−l. For a nonzero exponent vector with s active positions, the active polynomial has exactly s distinct roots with multiplicities between 1 and m−1. It cannot be an mth power times a constant. Its character sum has absolute value at most (s−1)√q by Weil's bound. The inactive factors exclude at most l−s additional roots at which the summand had absolute value at most one. There are binom(l,s)(m−1)ˢ such vectors. Summing their errors gives l(m^(l−1)−1) for removed roots and l(m−1)m^(l−1)−mˡ+1 for the coefficient of √q. Subtract mˡ for the zero step. When m=1 the formula follows directly by counting the l excluded roots and t=0. [Weil, *On some exponential sums*](https://doi.org/10.1073/pnas.34.5.204) · [Chang's multiplicative subgroup application](https://arxiv.org/pdf/1608.05449)

Suppose Nₖ>0 and fix one progression P of length k in H. As h ranges over aH, each point of aH belongs to exactly k of the translates hP, counted with multiplicity. Within each hP at most r₃(k) indices can survive with a common label. Summing gives the stated coset inequality and |D|≤1+(q−1)r₃(k)/k.

For a sequence of output primes p growing to infinity, take l=⌊c log₂ p⌋ for any fixed 0<c<λ/2. If m≤p and log₂ q=(λ+o(1))(log₂ p)², then lmˡ/√q→0 and (1) gives Nₖ>0. Roth's theorem gives r₃(k)/k→0. Any collection of **unshifted** multiplicative characters with values in F_p^× has a common kernel of index dividing p−1. Their orders all divide p−1, and the index of the common kernel in a cyclic group is their least common multiple. Arbitrary postprocessing of the character tuple preserves constancy on these cosets. For a general p-color function the coset-index hypothesis is a genuine restriction. [Roth, *On certain sets of integers*](https://doi.org/10.1112/jlms/s1-28.1.104)

## Several shifted characters

**PROVED ON PAPER.** Fix s distinct shifts b₁,…,bₛ in F_q and multiplicative characters χⱼ of orders mⱼ≥2. Permit any function of the tuple (χⱼ(x+bⱼ)) and any deletion of inputs. Let W=(∏mⱼ)^(k−1), with 3≤k and 2k<q. Define

    E₀ = s + binom(2s(k−1),2),
    M = q/W,
    B = s(k−1)(√q+1) + 1 + (k−1)E₀.

If M>B, every retained domain D whose graph avoids proper progressions satisfies

    |D|/q ≤ E₀/q + (r₃(k)/k)·(M+B)/(M−B).                         (2)

To see the uniformity required for deletion, fix a slot i∈{0,…,k−1} of an ordered progression and anchor it at x. For its tuple to stay constant, for every offset v∈{−i,…,k−1−i} other than zero and every j, the quantity 1+vt/(x+bⱼ) must belong to ker χⱼ. Exclude x=−bⱼ. Exclude also any x for which two different pairs (j,v) and (j′,v′), using any offsets from ±1,…,±(k−1), have the same root −(x+bⱼ)/v. Different offsets give at most one exceptional x per pair. For equal offsets, distinct shifts give no collision. The union E has size at most E₀ and works simultaneously for every anchor slot.

At any x outside E the s(k−1) linear factors have distinct roots. Expand the indicators as before. Every nontrivial term is a power-character sum for a common character of order lcm(m₁,…,mₛ). Each active root occurs with an exponent nonzero modulo this order. Weil's bound and the missing inactive roots show that the number of admissible nonzero steps differs from M by at most s(k−1)(√q+1)+1. This includes the missing roots in the all-trivial term and subtracts t=0. Requiring every other position of the progression to avoid E discards at most (k−1)|E| steps. Thus each good anchor in each slot appears in between M−B and M+B ordered progressions whose points all avoid E and whose full tuples are constant.

Count the same ordered progressions from their first slot to see that there are at most q(M+B). Each has at most r₃(k) retained sites. Summing instead over the k possible slots and the retained anchors outside E yields k|D∖E|(M−B)≤r₃(k)q(M+B), which proves (2). Distinctness of the k input sites uses t≠0 and k<q.

If each mⱼ≤p and log₂ q=(λ+o(1))(log₂ p)², the number of distinct shifts needed by a **full** progression-free graph is at least (λ/4−o(1))log₂ p. Indeed, suppose along a subsequence s≤(λ/4−ε)log₂ p for some ε>0 and take k=3. A center outside E exists. Even before excluding progressions through E, its count of nonzero constant-tuple steps is at least q/(∏mⱼ)²−2s(√q+1)−1. This is positive by the strict margin in the bound on s.

More generally, if s=o(log p), take k−1=⌊c(log₂ p)/s⌋ for any fixed 0<c<λ/2. Then k→∞, B/M→0 and E₀/q→0. Formula (2) forces the retained density to tend to zero, even if the shifts, the characters and the entire map applied to the tuple vary with p. For fixed s one may take any coefficient below λ/(2s) in k/(log₂ p). This proof uses no independence assumption about the retained sites.

There is also an explicit density-dependent rank statement. If the retained density is at least δ>0, fix any k with r₃(k)/k<δ. Then liminf s/(log₂ p)≥λ/(2(k−1)). A subsequence with a strictly smaller ratio would have B/M→0 in (2) at this fixed k and would contradict the choice of k. Roth's theorem supplies such a k for every fixed δ.

## Reproduction

**COMPUTED.** The checker verifies the Jacobi and growing-k inequalities by integer comparisons for all 353 odd-prime/index pairs with q<200. It also counts normalized progressions for the index-four subgroup at q=65,537. There are four nonzero starting steps for length eight, and none for length nine. In the quadratic residues at q=29 every site lies in four multiplicative translates of a fixed four-term progression, the averaging bound is ten, and direct enumeration gives six as the actual cap. For two shifted characters of orders 2 and 4 at q=257, excluding the 15 exceptional sites leaves exactly 40 ordered constant-tuple four-term progressions, as counted independently from each of their four slots. At q=262,147, two quadratic characters at shifts 0 and 13 give the rational upper bound 51,740,510,112/59,841,606,425 on survivor density by (2). [Exact checker](../work/phase32_character_counts.py) · [Transcript](../work/phase32_character_counts.log)

    python work/phase32_character_counts.py
