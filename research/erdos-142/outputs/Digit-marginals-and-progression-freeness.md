# What digit marginals can detect about integer three-term progressions

**PROVED ON PAPER.** For every fixed number of digits at least two and every ε>0, there are arbitrarily large intervals [0,N) containing equal-size sets A and B with all the following properties.

- A is three-term-progression-free and has size at least c·r₃(N), for a positive c depending only on ε and the number of digits.
- Every progression-free subset of B has size at most ε|B|.
- With the stated mixed-radix digits, **every proper labelled joint digit histogram is exactly identical** for A and B. Each of these marginal distributions is the product of the uniform distributions on its digit supports. The full entropy also agrees because the two sets have equal size.

The histograms retain which digit values occur. The obstruction therefore applies to order-sensitive functions of these histograms as well as entropy. Statistics using all digit values jointly, such as a conditional progression count within each complete fibre, can distinguish the sets. The result does not assert that A is an exact maximizer.

A second theorem below gives a progression-free integer set whose low-order digit marginals are close to uniform on full consecutive digit alphabets. Both results are independent of the planar tiles.

## Exact equality of every proper digit marginal

**PROVED ON PAPER.** Fix d≥1. Let X₁,…,X_d be progression-free sets of nonnegative integers. Give each Xᵢ a label map ℓᵢ onto ℤ/q with equal fibre sizes. Let s divide q, and choose an ordinary progression-free set S of size s in [0,q/2). Any modular row x+z=2y in S is an ordinary row, since both x+z and 2y lie in [0,q). Write φ=∑ᵢℓᵢ(xᵢ) mod q, represented in [0,q). For each protected column x=(x₁,…,x_d) give its remaining digit y the following choices.

| Set | Permitted values of y in column x |
| --- | --- |
| A | (φ+S) mod q |
| B | s⌊φ/s⌋, …, s⌊φ/s⌋+s−1 |

Each column has s points. Omitting y leaves the same uniform distribution on all columns in both sets. If one omits xⱼ instead, fix all remaining protected digits. As xⱼ runs through its support, φ takes every value equally often. For each fixed y, exactly s labels φ offer that y in A, and exactly s labels φ offer it in B. Thus every projection omitting one coordinate is product-uniform on its support in both sets. Further projections give the claim for all proper coordinate subsets.

**PROVED ON PAPER.** Encode y as the least significant digit, followed by x₁,…,x_d in order. For a digit in [0,W), use radix 2W−1, with no radix needed for the highest digit. If the encoded integers satisfy a midpoint equation, reducing modulo the first radix shows that the two endpoint digits sum to twice the middle digit: the difference is a multiple of the radix and has absolute value at most 2W−2. Subtract and divide to repeat this in every coordinate. Each protected digit must then be constant along the row, so every progression is entirely inside one column. The columns in A have no nonconstant progression even modulo q. The columns in B are ordinary intervals of length s. Its **exact** largest progression-free subset therefore has size r₃(s)·∏ᵢ|Xᵢ|.

**PROVED ON PAPER.** To achieve the stated ε, choose s with r₃(s)/s≤ε by Roth’s theorem. Take S to be any s integers with ternary digits from {0,1}, which are progression-free by the no-carry argument above. Choose q divisible by s and larger than twice the maximum of S. For i<d, choose q such ternary integers as the fixed Xᵢ and label them bijectively. For X_d take an extremal progression-free subset of [0,L), discarding at most q−1 sites so that its cardinality is divisible by q, then label it evenly. For all sufficiently large L this leaves at least r₃(L)/2, since even the elementary ternary construction gives r₃(L)→∞. Write K for the product of the fixed lower radices. The encoding lies in [0,KL), and tiling into K intervals gives r₃(KL)≤K r₃(L). Thus A has at least (s∏ᵢ<d |Xᵢ|)/(2K) times the extremal size for N=KL. The constant may decrease with the number of digits and ε. [Roth density theorem, including a quantitative strengthening](https://arxiv.org/abs/2302.05537)

**COMPUTED.** With three protected digits, q=9 and S={0,1,3}, both encoded sets have 2187 sites. Every proper histogram matches exactly. B contains 729 nonconstant integer progressions and its largest progression-free subset has size 1458. The standard-library verifier tests the encoded integers directly, including all possible integer steps. [Exact digit verifier](../work/phase11_entropy_marginals.py)

## Consecutive digit alphabets in a spherical example

**PROVED ON PAPER.** For integers d≥3, m≥2 and 1≤t≤d−2 there is an integer radius-squared R such that the shell

    E_R = {x ∈ {0,…,m−1}^d : x₁²+⋯+x_d²=R}

has at least mᵈ/(4dm²) points. For the uniform measure on this single shell, **every t-coordinate marginal** has total variation distance from uniform on {0,…,m−1}ᵗ at most

    sqrt( t·ln(d(7+4 ln m))/(d−2) ).

Using base 2m to encode the shell gives an integer progression-free set. Coordinatewise midpoint equations follow by no carry. The parallelogram identity then forces equal endpoints because all three squared norms are R. For m=2ᵈ, the containing interval has length N=(2m)ᵈ and the set has density at least 2^(−3d)/(4d), which is exp(−O(√ln N)). At the same time the displayed total variation tends to zero for t=o(d/ln d). Uniformity here is on the m allowed digits per coordinate. In the integer encoding the radix has 2m positions.

**PROVED ON PAPER.** Let X₁,…,X_d be independent and uniform on {0,…,m−1}, and write Sⱼ=∑ᵢ≤ⱼXᵢ². Use natural logarithms for entropy. First, the ordered collision count for two squares is at most m²(7+4 ln m). To see this, write a²+b²=c²+e². The case a=c accounts for m² solutions. For a>c choose u=a−c>0 and v=e−b>0; reversing the pairs gives the same count for a<c. Put g=gcd(u,v). Solutions in c,b satisfy u(2c+u)=v(2b+v), so differences between solutions are multiples of (v/g,u/g). In the m-by-m range there are at most 1+mg/max(u,v) solutions for fixed u,v. For max(u,v)=j the sum of the gcds is at most 2jτ(j), because ∑ᵢ≤ⱼ gcd(i,j) ≤ ∑ₕ∣ⱼ h(j/h)=jτ(j). Summing over u,v and using ∑ⱼ≤ₘ τ(j) ≤ m(1+ln m) gives the bound. Jensen’s inequality for −ln converts the collision count into

    H(S₂) ≥ 2 ln m − ln(7+4 ln m).

The support of S_d has at most dm² elements, hence H(S_d)≤ln(dm²). The increments H(S_{j+1})−H(S_j) are nonincreasing: each increment is the mutual information between one fresh squared digit and the sum including it. Adding another independent digit cannot increase that mutual information by data processing. The last t increments therefore have sum at most t/(d−2) times H(S_d)−H(S₂).

**PROVED ON PAPER.** Since fixing the first t digits leaves a translated copy of S_{d−t}, the expected relative entropy of those digits conditional on S_d, measured from the uniform t-digit product, is H(S_d)−H(S_{d−t}). This is at most K=t ln(d(7+4 ln m))/(d−2). Markov’s inequality gives conditional relative entropy at most 2K with probability at least 1/2. Radii whose probability is less than 1/(4dm²) have total probability at most 1/4. Some radius satisfies both bounds. Its digit law is invariant under coordinate permutations, so the result applies simultaneously to every t-coordinate choice. Pinsker’s inequality gives the stated total variation bound.

**COMPUTED.** For m=8, d=32 and t=2, the radius-squared 555 has exact two-digit total variation 35439830614151338635409/2554780794157964666451904, about 0.01387. The independent one-dimensional and two-square counts are recomputed using integers. [Exact shell verifier](../work/phase11_entropy_spheres.py)

    python work/phase11_entropy_marginals.py
    python work/phase11_entropy_spheres.py
