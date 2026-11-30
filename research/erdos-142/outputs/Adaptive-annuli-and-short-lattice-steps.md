# Thinning integer digit annuli with short-step constraints

**PROVED ON PAPER.** In the balanced Behrend cube, even assigning a different annulus and a different integer linear tilt to every coset of a lattice cannot improve the leading Behrend coefficient if the lattice index is m^o(d). The proof finds a short progression at each occupied point sufficiently far below its own annulus roof, then counts the remaining points on two-dimensional grids. In contrast, a general progression-free residue mask of period q in each coordinate gives a positive lifting inequality and a precise test for when the lift would improve a lower bound.

## Adaptive annuli

Let X={0,…,m}ᵈ, with m→∞ and d comparable to log m. Let Λ be any sublattice of ℤᵈ of index Q with log Q=o(d log m). Independently for each coset g, choose an integer vector a_g whose entries have absolute value at most mᴬ, for some fixed A. Choose at most K=m^o(1) real intervals I_g,j of any widths and locations, including an empty family. In coset g retain precisely the digit vectors x for which

    h_g(x) = ‖x‖² + a_g·x ∈ ⋃ⱼ I_g,j.

**PROVED ON PAPER.** If the resulting set E avoids every proper coordinatewise three-term progression, then |E|≤m^(d−2+o(1)). In the integer embedding of radix 2m+1 this gives log₂(N/|E|)≥(2√2−o(1))√log₂N at N=(2m+1)ᵈ. Singleton intervals realize the exponent d−2 up to m^o(1). This extends the annulus method to adaptive center and radius choices on individual residue classes. An earlier result allows any set of complete unshifted levels without residue filtering. Neither statement covers arbitrary point deletions. [Complete squared-norm levels](Complete-shells-in-a-digit-cube.md)

### A short step through each deep point

Write r=⌊d/2⌋ and M=max_g ‖a_g‖∞. Choose an integer b=m^o(1) for which

    (b+1)ʳ > Q²,             (b+1)ʳ > Q(1+2db(2m+M)).

For instance take b equal to the ceiling of [4Q²d(2m+M+1)(m+1)]^(1/r). Since b=m^o(1), b≤m eventually and both inequalities follow. Call a digit coordinate active if it lies between b and m−b inclusive. Points with fewer than r active coordinates have at least d/2 digits in the two outer strips of width b. Their count is at most 2ᵈ(2b)^(d/2)(m+1)^(d/2), which is o(m^(d−2)).

Take a remaining y in E, and fix one of its intervals I with y's height in I. For vectors v in {0,…,b} on r active coordinates and zero elsewhere, consider the pair (v mod Λ, (2y+a_g)·v). The integer dot product has at most 1+2db(2m+M) values. Two distinct vectors give the same pair. Their difference z lies in Λ, is orthogonal to 2y+a_g, and has 0<‖z‖²≤db². Both y±z stay in X and in the same coset as y. Their heights both equal h_g(y)+‖z‖². If this stays below the upper endpoint of I, both are retained and form a proper progression through y. Thus every remaining occupied point has height within db² of its own interval's finite upper endpoint. The proof applies whether an endpoint is included or excluded.

### Counting the coset-dependent roofs without paying their number

Split off two disjoint blocks of r coordinates. Send a vector v∈{0,…,b}ʳ to the pair of residues of (v,0) and (0,v), where all unused coordinates are zero. Since there are at most Q² pairs, a collision supplies a nonzero u∈ℤʳ with ‖u‖∞≤b whose two copies U,V are both periods in Λ. They have disjoint supports and the same squared length B. Partition X into the grids obtained by intersecting X with translates of ℤU+ℤV. Every grid stays within one coset, even when different translates belong to the same coset.

Each line along u in a single block starts at a unique digit vector x for which x−u lies outside the cube. By a union bound at the digit faces, there are at most ‖u‖₁(m+1)^(r−1) starts. The two blocks are disjoint, so there are at most ‖u‖₁²(m+1)^(d−2) grids, including all possibilities for unused digits.

On any such grid put x=x₀+iU+jV, using a start x₀ in the cube. Then

    h_g(x) = h_g(x₀) + B(i²+j²) + e i + f j,
    e = (2x₀+a_g)·U,     f = (2x₀+a_g)·V.

At each integral height R, (i,j) injects into representations of the integer

    4B(R−h_g(x₀)) + e²+f² = (2Bi+e)² + (2Bj+f)²

as a sum of two squares. For a nonempty level the right side is bounded by m^O(1) uniformly in the grid, since mᴬ bounds all tilts. At zero there is at most one representation. For a positive integer n there are at most 4τ(n)=m^o(1) representations by the two-square formula and the divisor bound. On each grid the K roofs contribute at most K(db²+2) integral heights. Multiplying by the grid count gives |E|≤m^(d−2+o(1)). The integer coefficient follows by adding the digit loss d+o(d) to the radial loss (2−o(1))log₂m and applying arithmetic–geometric mean. [Jacobi's two-square formula](https://isa-afp.org/entries/Sum_Of_Squares_Count.html)

In fact the linear tilt may also vary between the K intervals in one coset. Apply the short-step argument with the tilt of any interval containing the chosen middle. Count its roof on the same congruence grids using the corresponding two linear coefficients, then sum the K bounds.

## A positive transfer for genuinely nonlinear masks

**PROVED ON PAPER.** Suppose q is an odd prime, q≤m+1, and C⊂F_qᵈ avoids all nonconstant progressions. Write α=|C|/qᵈ. There is a squared-norm band of width q² and a translate of C modulo q whose intersection A inside X is progression-free and satisfies, for an absolute constant c>0,

    |A| ≥ c (m+1)ᵈ α q² / (m²√d + q²).

Indeed, for uniform independent digits the variance of the squared norm is at most dm⁴. Chebyshev places three quarters of X within two standard-deviation bounds m²√d of its mean. Partition this range with the half-open bands [jq²,(j+1)q²). At most 2+4m²√d/q² of them meet this range. Choose the fullest, then average over translates of C. If y±z and y were all retained, reduction modulo the odd prime q would force z≡0 modulo q. The difference between the mean of the endpoint squared norms and the middle squared norm is ‖z‖². The half-open band forces ‖z‖²<q², so z=0.

To test this construction at leading order, suppose d→∞, log₂q/d→t>0, log₂(1/α)/d→u, and choose log₂m/d→w≥t. The guaranteed coefficient is

    (1+u+2(w−t))/√w.

If 1+u≥4t, this expression is minimized at w=(1+u−2t)/2, with value 2√(2(1+u−2t)). Otherwise its minimum is at w=t and equals (1+u)/√t, the coefficient from the mask at its native scale. In the interior regime beating 2.646363597 requires 2t−u>0.124594964… . For the existing codimension-one constructions with d/log₂q near 0.14279, t and u are both near 7. The minimum is at the native scale. Thus the available code yields no leading improvement through this transfer. When q=m^o(1) the lattice qℤᵈ has index m^o(d), already covered by the adaptive obstruction above. [Finite-field graph construction](Logarithmic-dimension-full-graphs.md)

**COMPUTED.** One four-dimensional digit cube checks 89 explicit deep middle points for independently assigned residue tilts and intervals. Its 484 congruence grids verify all 4,096 completed-square identities on the cube. In a separate ternary mask example the best translate preserves eight sites in the band, and the checker tests all surviving midpoint equations directly. The dimension-uniform statements are paper proofs. [Exact checker](../work/phase33_shell_thinning.py) · [Transcript](../work/phase33_shell_thinning.log)

    python work/phase33_shell_thinning.py
