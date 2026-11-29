# An open footprint separating finite height tests from bounded squared-distance height

**PROVED ON PAPER.** There is an open set of positive area in the planar torus with a bounded continuous height that is strictly midpoint-convex on all rows with distinct endpoints. Every finite subset supports the EHPS squared-distance inequality after a finite rescaling. Nevertheless, even after any area-zero deletion, the whole footprint admits no bounded height satisfying the EHPS inequality. The construction already gives the analogous circle example. The separation concerns this explicit footprint and does not improve the density record.

## The circle construction

**PROVED ON PAPER.** Work in ordinary coordinates in [0,1). A base coordinate e in (0,1/16) is assigned either colour c=0 or c=1. Select both points e+c/4 and e+c/4+1/2. Assign at most one colour to each e and use disjoint open intervals as domains of the colours. The selected set A is open. For every modular midpoint x+z=2y in A, the residual e(x)+e(z)−2e(y) is a multiple of 1/4 and has absolute value less than 1/8. It vanishes. If e(x)=e(z), all three base coordinates coincide. Two distinct endpoints would then be antipodes, whose two possible midpoints lie in the other colour. Thus distinct endpoints have distinct base coordinates. The bounded continuous height h(x)=e(x)² gives midpoint gain (e(x)−e(z))²/2, strictly positive for distinct endpoints. Equal-endpoint rows have zero gain. On each finite subset one constant rescales the strictly positive gains to dominate every ordinary squared endpoint distance.

**PROVED ON PAPER.** For n=1,2,…, set b=2^(−n−5) and use the disjoint base patches (b,3b/2). Place a root at 5b/4. At level k≤n, use the centers

    5b/4 + σ₁d₁ + … + σₖdₖ,       dⱼ=b/4^(j+1),       σⱼ ∈ {−1,1}.

Around each center put an open interval of radius dₙ/8, assigning colour k modulo 2. All intervals lie inside the patch since the total displacement is at most b/12. Distinct centers differ by at least dₙ. Indeed each displacement is an integer multiple of dₙ and, at a first differing signed digit, the sum of all later differences has magnitude at most two thirds of that digit's place value. The same argument covers words of unequal lengths by appending zero digits. This specifies A completely.

**PROVED ON PAPER.** Keep the same interval offset at every vertex of a tree. For a selected parent y based at e and of colour c, choose the following children of colour c′=1−c, at distance d=dₖ₊₁ in the base coordinate.

    x = e−d+c′/4,             z = e+d+c′/4+1/2.

Then x+z=2y modulo one for either antipodal choice of y. The ordinary distance z−x=1/2+2d exceeds 1/2. If H satisfies the squared-distance inequality then max(H(x),H(z))>H(y)+1/8. Repeating through n generations forces a height range greater than n/8. Every n occurs. For the circle distance convention there is also a positive uniform gain, since that endpoint distance is 1/2−2d>3/8.

**PROVED ON PAPER.** If a null set is removed, for each finite tree all but a null set of common offsets preserve every selected point of that tree. Hence the same height-range obstruction holds. The same reasoning permits ignoring any null exceptional set on which a height is unbounded, if the inequalities hold pointwise on the remainder.

## Passing to positive planar area

**PROVED ON PAPER.** Set S=A×(0,1/8). Its bounded continuous height e(x)²+y² has strict gain on every distinct-endpoint modular midpoint row, since the vertical coordinates have their ordinary midpoint. For each tree, use a common horizontal offset and a common vertical coordinate. Each vertex and each antipodal choice is a translation of the open parameter rectangle. A finite union of null preimages cannot exhaust that rectangle. All the preceding quantitative obstructions therefore survive arbitrary planar null deletions. If one first removes a single null set and then tests every finite subset, each finite test still passes.

## A local inequality for measurable regions with three lifts

**PROVED ON PAPER.** Let B be a measurable base set contained in a square of side ℓ<1/4 inside (0,1/2)². Suppose at each b∈B at least three of the four points b+v/2, v∈{0,1}², are selected with height at most a. For each pair b,c∈B and every nonzero tag difference δ∈{0,1}², there are selected endpoint tags v,w with v XOR w=δ. Two sets of three tags must intersect after any prescribed shift. All four modular midpoint lifts are

    (b+c)/2 + δ/4 + t/2,         t ∈ {0,1}².

At least one endpoint coordinate differs by at least 1/2−ℓ. Under the EHPS unit squared-distance inequality, every selected one of these midpoints has height at most a−(1/2−ℓ)²/2. The twelve indicated translates of (B+B)/2 are pairwise disjoint because their quarter-grid translations differ in at least one coordinate and their coordinate widths are less than a quarter. If a−(1/2−ℓ)²/2 is less than the global height infimum, all twelve translates are holes. Brunn–Minkowski bounds their total inner area below by 12 times the area of B, by compact approximation when necessary. For two different sets B,C in the same square the same proof works if every B-tag set and C-tag set have sizes summing to at least five, or both have size two with distinct tag-line directions. Replace (B+B)/2 by (B+C)/2.

**PROVED ON PAPER + COMPUTED.** For an example use r=1/48, the two open squares (0,r)² and (3r,4r)×(0,r), and all four lifts of their union B. This seed admits height 2‖b‖² because all selected midpoint triples have identical endpoint tags and the ordinary midpoint in base coordinates. The height is at most 34r², below the required drop 25/288. Consequently every extension retaining these heights and a nonnegative height elsewhere must omit the twelve translated midpoint averages. Their total area is 1/64, compared with 1/96 for the translates of B alone. Each averaged set has a third rectangle, between its two original ones. The extra forced area is 1/192.

**COMPUTED.** Run `python work/phase8_dyadic_height.py` to check the tree rows through depth nine and the rectangle areas with exact fractions. The all-depth argument is above. [Checker](../work/phase8_dyadic_height.py)
