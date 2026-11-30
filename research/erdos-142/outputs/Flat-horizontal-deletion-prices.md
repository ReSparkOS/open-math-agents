# The price of an insertion in the low horizontal band

**PROVED ON PAPER.** Fix the flat tile at ε=10⁻⁹. In the physical band 5/24<y<1/3, let A be any measurable collection of zero tags to insert, and let D be any measurable deletion from the original right half of this band. If a measurable set containing A and the remaining right-half points admits a midpoint height, then

    |D| ≥ |A| − (3ε/16 − ε²/8).

This holds for arbitrarily interleaved real heights, for arbitrary deletions in other parts of the tile, and for A of any shape. The additive term is below 1.875×10⁻¹⁰. The entire possible left zero-tag region in this band has physical area (1/4−ε)²/8, about 0.0078125. Every point there is below the original zero-score cutoff.

**PROVED ON PAPER.** At this ordinate the original right semicircle, 1/2<x<1, is occupied except at the two sum gaps x+y in [13/12,13/12+ε] or [29/24,29/24+ε/2]. Below the first gap, the lower old polygon applies; between the gaps, the upper-right old polygon applies. Above the second one, x>3/4 and the tag-10 base has 0<a<1/2 and ε<n=2(x+y)−29/12<1/4. These are strict physical memberships. The second slit is clipped at x=1, so the total missing horizontal length is exactly

    g(y) = ε + min(ε/2,y−5/24).

At a.e. y the final horizontal section is a measurable subset of a unit circle admitting a strict midpoint height. Its total length is at most 1/2 by the circle theorem. In detail, each translated grid of order m permits at most ⌊m/2⌋+1 sites, and averaging the same inequality over all grid offsets weights each site equally. Taking m to infinity proves the sectional bound, even for an unbounded nonmeasurable height. Thus |Dᵧ|≥|Aᵧ|−g(y). Integrating only on the ordinates where A is proposed is also valid. The full integral of g is 3ε/16−ε²/8. In the zero chart the condition y<1/3 is a+n<1/4, and the available base triangle has a>0, n>ε and a+n<1/4. Its physical Jacobian is 1/4. [Circle theorem, including completed Lebesgue measure](CircleHeightOptimum.lean) · [Flat tile definitions](FlatCornerData.lean)

## How much the designated odd chains can prove

**PROVED ON PAPER.** Consider the previously certified horizontal family that assigns a single odd period m to abscissa 1/2−ρ when 1/(m+2)<ρ<1/m. A rooted chain for an insertion P₀ requires the partners Pⱼ=P₀+(j/m,0), 1≤j≤(m+1)/2. For the 499,997 odd denominators 9≤m≤M=1,000,001, the best universal lower bound for the cost of **hitting these designated partner sets** is exactly

    |D| ≥ |A| / 499997.

For a fixed m the entire annulus of possible roots has horizontal width 2/(m(m+2))<1/m, so its different partner translates have pairwise disjoint abscissa ranges. If D hits every designated chain rooted in Aₘ, integrating the pointwise hitting inequality gives |Aₘ|≤|D|. The same proof works for fractional hit weights 0≤d≤1 with integral cost. Sum over the 499,997 periods to obtain the bound. [Canonical annuli and their row certificates](Flat-wall-horizontal-odd-chains.md)

**PROVED ON PAPER.** To attain that bound in the hitting problem, take the one physical donor rectangle E given by

    1/2+1/(2M²) < x < 1/2+1/M²,      |y−13/40|<ε.

For each of those periods propose Aₘ=E−(1/m,0). The Aₘ are disjoint; at every point their designated first partner is in E. The abscissa lies in the correct annulus since 1/M²<2/(M(M+2)). With u=y−1/3 the height-range conditions ρ−1/8+ε/2<u<ρ−1/(2m) follow from m≥9 and ρ=1/m−(x−1/2), where x is the donor abscissa.

All the original partners are occupied before the deletion. Their sums x+y are within ε+1/M² of 33/40+j/m for an integer j. The two old gap positions differ from 33/40 by 31/120 and 23/60. Both reduced denominators are even, while m is odd. Their distances from j/m are therefore at least 1/(120M)>2ε+1/M². Thus both narrow gaps are avoided everywhere in the donor rectangle. As the annuli choose disjoint m, adding periods 5 and 7 changes no designated chain at these particular roots.

**PROVED ON PAPER.** This incidence calculation pinpoints why reweighting those same designated chains cannot establish the cost of an actual repair. On the last example the canonical fractional hitting optimum is |A|/499997. But every real admissible repair must obey the sectional circle bound above. At each affected ordinate |Aᵧ|=499997/(2M²), so necessarily

    |D| / |A| ≥ 1 − 3εM²/499997
              = 496996993999997 / 499997000000000 > 0.99399.

Deleting E only hits the designated certificates. Feasibility after that deletion is excluded by the stronger inequality. The sharp matching calculation is limited to one canonical witness per root. Other odd periods, other finite configurations at those roots, or the translated-grid capacity inequalities can supply additional constraints. Outside the specified physical band the sectional estimate here makes no claim.

**COMPUTED.** Run `python work/phase30_fractional_price.py --geometry`. The script checks the right-half geometry and the entire left triangle from their physical inequalities using two exact-real counterexample queries. It also checks every rational comparison, area and gap estimate used in the example. [Exact checker](../work/phase30_fractional_price.py) · [Transcript](../work/phase30_fractional_price.log)
