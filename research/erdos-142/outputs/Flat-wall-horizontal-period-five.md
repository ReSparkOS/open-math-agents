# A four-point obstruction to inserting the zero tag

**PROVED ON PAPER.** At physical ordinate 43/120 the flat tile already contains the points with abscissae 23/40, 31/40 and 39/40. They belong respectively to the lower old polygon, upper-right old polygon and tag-10 sheet. Inserting q=(3/8,43/120) would complete four consecutive sites P₀,P₁,P₂,P₃ spaced 1/5 apart. Each is the modular midpoint of two others.

| Middle | Endpoints | Squared ordinary chord |
|---|---|---:|
| P₀ | P₂, P₃ | 1/25 |
| P₁ | P₀, P₂ | 4/25 |
| P₂ | P₁, P₃ | 4/25 |
| P₃ | P₀, P₁ | 1/25 |

Every site occurs as an endpoint twice and as a middle once. Adding the four unit-weight inequalities therefore gives 0≥2/5. This excludes any real-valued height, without requiring any ordering on old and new sites. Requiring only strictly positive gains already suffices.

**PROVED ON PAPER.** The same pattern moves over a whole open region. Write ε=10⁻⁹, L=7/12, h=1/4, δ=3/67 and b₀=1/12+2ε−δ. The prospective new point P₀ has physical coordinates ((1−a)/2,(1−L+a+n)/2). The following are the exact translations of the ordered pattern above for which its three partners occur in the original full tile and P₀ lies in the fixed new base strip:

    1/5 < a < 2/5,       ε < n < 7/40,
    n < 1/20  or  a > n+3/20+b₀.

The original test point has (a,n)=(1/4,1/20). It passes the second clause strictly. For the third partner P₃, wrapping the horizontal coordinate would put it below 1/10 with low ordinate, outside every piece. Without wrapping its sum exceeds the old cap, so it must have tag 10. Its base parameters are (a−1/5,n+1/5). The conditions 1/5<a, n<7/40, and the displayed disjunction now follow directly from that tag's strip. The first partner must also have abscissa above 1/2: below that boundary it could only have tag 00, at level n+2/5 higher than the strip. Equality belongs to no polygon. Hence a<2/5.

Conversely, on the displayed region the three translates are unwrapped. The sums for P₁ and P₂ are 109/120+n/2 and 133/120+n/2, respectively. These put P₁ strictly in the retained lower old polygon and P₂ in the upper-right old polygon. The third is in tag 10 by the displayed inequalities. For all these parameters P₀ fails the original curved zero cutoff, as checked independently below. [Original physical tile](FlatCornerData.lean) · [Zero-score definition](FlatCornerFootprint.lean)

**LEAN-CHECKED.** The excluded physical area is exactly

    89918748191 / 16080000000000 = 0.0055919619521766…

The (a,n) and physical areas differ by a factor four. Below n=1/20 the abscissa width is 1/5; above it the width is 2/5−n−3/20−b₀. Integrating both widths and dividing by four gives the fraction. Lean calculates it directly in the physical coordinates from three rational open trapezoids, with the two separating vertical lines restored up to measure zero. This patch is disjoint from the previously excluded horizontal order-three patch, whose a-values all exceed 2/5. The result gives no conclusion for absent sites outside the tested regions. [Lean area certificate](FlatFiveArea.lean) · [Order-three patch](Flat-wall-unordered-three-cycle.md)

**COMPUTED.** Two exact-real counterexample queries establish that the displayed region characterizes these three translated partners and misses the prior zero-score cutoff. The same checker verifies that the four modular equalities hold for q, that the height coefficients cancel and that the squared chord sum is 2/5. Run `python work/phase29_orbits_referee.py`. [Checker](../work/phase29_orbits_referee.py) · [Output](../work/phase29_orbits_referee.log)

**LEAN-CHECKED.** On every point of the entire stated region the two old partners and one odd partner belong to the unchanged flat tile. Adding the proposed point forces four incompatible modular rows for any real height. The same theorem specializes to (45,43)/120. The disjoint union with the earlier period-three region has exact ordinary physical area 5635749860560000603/964800000000000000000. [Universal geometric theorem](FlatFiveRegion.lean) · [Combined disjointness and area](FlatFiveForbiddenArea.lean) · [Lean log](../work/phase29_five_combined_lean.log)

**COMPUTED independently.** Claude's 92-point certificate for the same insertion also verifies. All 92 point coefficients cancel exactly. The 92-point set is inclusion-minimal, and the four-point obstruction uses three different partners. [Claude's certificate](https://github.com/ReSparkOS/open-math-agents/blob/880c1db45c203672dae257ee2c7298b4268b6755/attachments/0187/insert_certificate_92rows.json) · [Independent verifier](../work/phase29_claude_referee.py) · [Verifier output](../work/phase29_claude_referee.log)
