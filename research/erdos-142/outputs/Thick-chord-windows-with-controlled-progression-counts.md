# Thick chord windows with a prescribed progression count

**PROVED ON PAPER.** Let T⊂[0,1)² be measurable of area θ∈(0,1). Assume that h is measurable, that 0≤h≤B on T with B≥1, and that every modular midpoint row x+z=2y mod 1 in T satisfies

    h(x)+h(z)−2h(y) ≥ ‖x−z‖²,

with the ordinary Euclidean distance between the physical representatives. Fix 0≤σ<1 and put β=log₂(1/θ). There is a product height window of measure

    μ ≥ c(θ,B,σ) (log₂ N)^(1/4) · 2^[−2√(β(1−σ)log₂ N)]

for every sufficiently large N. For one fixed slope, at **every** starting offset, the number of ordinary increasing three-term progressions of visiting indices is at most N^σ times the number of visits. At σ=0 that slope can have zero progressions. For σ>0 the output is a set with controlled progression count and may contain progressions.

## Slope and slice

Put k=⌈√((1−σ)log₂N/β)⌉, D=2k, R²=(k/18)N^[−(1−σ)/k], and w=R²/2. On Tᵏ use the sum H of the k planar heights. For a modular row in any single half-open H-window of width w, summing the chord inequalities gives ‖x−z‖²<2w=R².

Let E be the projection to the D-torus of the closed Euclidean ball of radius R about zero. Its Haar measure is at most πᵏR^(2k)/k!, even when different parts of the ball have the same torus image. Since k!≥(k/e)ᵏ and eπ<9, this is at most 2^(−k)N^[−(1−σ)]. For a Haar-uniform slope b, multiplication by any nonzero integer 2d preserves Haar measure. The expected number of integers d with 1≤d≤⌊(N−1)/2⌋ and 2db∈E is therefore at most 2^(−k−1)N^σ. Choose a slope at or below this expectation. The bound uses only linearity of expectation, so the different multiples of b need not be independent.

At any offset, if the indices n−d,n,n+d visit the same window, their endpoint difference is a representative of 2db or its negative, and E is symmetric. Thus each visiting middle supports at most 2^(−k−1)N^σ proper rows. This proves the stronger pointwise count for every offset and for any single window of this width. At σ=0 the integer number of candidate steps is zero.

For the window mass, take k independent points with the normalized area law on T. The variance of H is at most kB²/4. An interval of length 2B√k about its mean has probability at least 3/4. Cover it by at most 2+2B√k/w fixed half-open windows of width w. Once w≤B√k, one has torus measure at least

    (3/16) θᵏ w/(B√k) = θᵏ √k N^[−(1−σ)/k]/(192B).

The condition w≤B√k holds eventually at the chosen k. The exponent βk+(1−σ)(log₂N)/k is at most 2√(β(1−σ)log₂N)+β. Averaging the visits at the fixed slope over the starting offset gives Nμ, so some offset attains at least this many and satisfies the same progression budget. The σ=0 argument for fixed tiles already appears in the single-window transfer. [Earlier single-window proof](Seven-polygon-lower-bound.md)

## Comparison with a row-count barrier

**PROVED ON PAPER.** If T has a fixed finite partition into convex charts up to a null set, then on the interior of each full-dimensional chart the bounded midpoint-convex h is continuous and convex. This follows from ordinary midpoint rows inside that chart. Discarding chart boundaries retains its area and the chord inequality. The product sum H is convex on each product chart, so each window is a difference of two nested convex sets. This identifies a window in the same class as the parity-count barrier.

More explicitly, suppose the deep part of a fixed shell mask is covered by S disjoint convex patches, the remaining collar has measure c, and its full measure is μ. At each offset classify every deep visit by patch, time parity and the D winding parities. If two different indices have the same color, their integer midpoint visits their common patch. Distinct unordered pairs give distinct increasing progressions. Writing Z for deep visits, the number of rows is at least (Z²/M−Z)/2 where M=2^(D+1)S. Let Δ be the Haar-average number of rows divided by Nμ. Then

    μ ≤ 2c + 8M(Δ+1/2)/N.

Indeed if the expected Z is smaller than Nμ/2, μ≤2c. Otherwise Jensen gives (Nμ/2)²≤(E Z)²≤M(2NμΔ+E Z)≤MNμ(2Δ+1). Inserting the fixed convex collar decomposition replaces N in its bound by N/(1+Δ), up to absolute constants. For Δ≤N^[σ+o(1)] and subexponential-in-√log N window multiplicity, the leading deficit coefficient is consequently at least 2√(β(1−σ)). The matching construction above attains this coefficient. [Convex collars](Nested-convex-shells-and-integer-visit-density.md) · [Time and winding parity](ConvexBohrMidpoints.lean)

For the certified ridge example one can take the fixed 358-trapezoid inner witness, restricting the globally bounded chord height to its open cell interiors. The containment, exact witness area, and squared physical chord are explicit in the Lean files. This application uses the finite inner witness; the full curved footprint requires a separate partition or inner approximation argument. [Witness cells and their area](RidgeAreaFineWindow.lean) · [Containment](RidgeFootprintFine.lean) · [Bounded midpoint height](RidgeTile.lean) · [Physical squared distance](RefinedTileHeight.lean)

**COMPUTED.** An exact two-dimensional analogue enumerates all slopes and offsets modulo 17. The selected slope has five candidate steps at N=16. Among all 289 offsets there are 352 visits and 84 true increasing progressions. Every row has its middle inside the chosen window and its step in the common five-element list. [Checker](../work/phase33_thick_chord_rows.py) · [Transcript](../work/phase33_thick_chord_rows.log)

    python work/phase33_thick_chord_rows.py
