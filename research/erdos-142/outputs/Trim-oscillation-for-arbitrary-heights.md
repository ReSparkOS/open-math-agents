# Every squared-distance height on the limiting EHPS polygons needs unbounded range

**PROVED ON PAPER.** Let Tδ° be the union of the three open interiors in EHPS Definition 4.1, using trimming parameter δ. Suppose h is defined on Tδ° except possibly on a set of area zero. At every modular midpoint row among points in its domain, require h(x)+h(z)−2h(y)≥‖x−z‖², using ordinary representatives in [0,1)². For every 0<δ≤1/10000,

    sup h − inf h ≥ 1/(640000δ).

At δ=0 no bounded height satisfies the inequality. These statements allow arbitrary real heights with no measurability or continuity requirement. They constrain the height range for this polygon family. The published construction gives a range of order δ⁻², so the optimal order of the range remains open between these two estimates. [EHPS, Definition 4.1 and equation (4.2)](https://arxiv.org/html/2406.12290v1#S4)

## Seven boundary sites and their displacements

**PROVED ON PAPER.** On the line of ordinary coordinate sum 6/5, write pⱼ=(aⱼ,6/5−aⱼ). For j=3,4,5,7,8,9 take aⱼ=j/10. Use a₀=1, so that site 0 denotes the limit from the left side of the unit-square seam. The actual test points will lie strictly inside the square. The following table specifies an ordered pair of child sites for each parent.

| Parent | 0 | 3 | 4 | 5 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| Children | (3,7) | (7,9) | (0,8) | (3,7) | (0,4) | (7,9) | (0,8) |

**PROVED ON PAPER.** In each column the two child points have the parent as a modular midpoint because their indices sum to twice the parent modulo 10. Their ordinary horizontal coordinates differ by at least 1/5. Let 0<η≤1/10000, 0≤δ≤1/10000, L=1/200 and α=3η+δ. Replace pⱼ by pⱼ+(−η,v), using the same horizontal offset throughout. If a parent has vertical offset v, assign vertical offsets u,w=2v−u to its children as follows.

| Children | First child's offset u |
|---|---|
| (3,7) | max(α,2v+η) |
| (7,9) | −η |
| (0,4) or (0,8) | 0 |

**PROVED ON PAPER.** The new points retain the modular midpoint relation and the same horizontal separation. In each pair at least one child has offset of absolute value at most α. For (3,7), either u=α or w=−η. Every child satisfies |v′|≤2|v|+α. Start with site 4 at offset zero. Expand a node only when |v|≤L and the given finite depth limit has not been reached. Every point in this tree, including the sibling of a stopped branch, has |v|≤2L+α≤13/1250.

**PROVED ON PAPER.** All tree points lie in Tδ°. Their ordinary coordinate sums are between 6/5−η−(2L+α) and 6/5+(2L+α), strictly inside (7/6+δ,17/12). The upper-right polygon contains sites 0,7,8,9. Their first coordinates lie in (1/2,1), and all second coordinates lie in (0,1/2). At site 7, whose nominal second coordinate is 1/2, every occurrence is a child with v≤−η; the other three sites have nominal second coordinate at most 2/5. The upper-left polygon contains sites 3,4,5. Their first coordinates lie in (0,1/2) and second coordinates in (1/2,1). The last required inequality 2x₁+x₂>3/2+δ has slack v−2η−δ at site 3, positive since there v≥α. At sites 4 and 5 the nominal slack before trim is at least 1/10, which exceeds 2η+δ+2L+α. The root at site 4 therefore also meets every constraint. The low polygon is unused.

## Expected height increase on a finite tree

**PROVED ON PAPER.** Choose uniformly between the two children each time. Mark one child with |v′|≤α as the reset child, breaking a tie arbitrarily. The path is equivalently determined by independent fair choices of reset or other. Pick k as the unique integer with 2ᵏ≤L/(2α)<2ᵏ⁺¹, and use the depth limit n=2ᵏ⁻¹, meaning 2 raised to the power k−1. Here k≥2. Stop at the first time |v|>L or when depth n is reached, whichever comes first, and call this time τ.

**PROVED ON PAPER.** After a reset, |v|≤α. After j further steps, the recurrence gives |v|≤(2ʲ⁺¹−1)α. The root meets the same starting bound. Hence a threshold crossing by depth n requires a run of at least k consecutive other choices. Of the first n choices, the probability of such a run is at most n·2⁻ᵏ=1/2 by a union bound over its starting positions. Independent unused choices may be supplied after stopping. Therefore Eτ≥n/2=2ᵏ/4≥L/(16α).

**PROVED ON PAPER.** At any active parent the conditional expected height of its random child exceeds or equals the parent's height plus 1/50, since the horizontal endpoint separation is at least 1/5. Hold stopped paths fixed and sum these expected increases for the n steps. The expected terminal height is at least the root height plus Eτ/50. It follows that the height range is at least L/(800α). With η=δ>0 this is 1/(640000δ). With δ=0 we may send η to zero. The argument only evaluates a finite tree for each choice of parameters.

**PROVED ON PAPER.** Given a null deletion, translate the entire finite tree by one sufficiently small common vector. There is an open neighborhood of shifts preserving every polygon membership and ordinary representative chart, since all the finitely many sites are interior. The shifts for which some tree point hits the deleted set form a finite union of null sets. A remaining shift preserves all midpoint rows and all endpoint differences. The same range bound follows on the surviving domain. In particular, the conclusion also applies to essential bounds whenever these are defined.

**COMPUTED.** The exact rational checker verifies the seven nominal rows, all relevant polygon inequalities and the child-offset bounds on their piecewise-affine parameter domain. It also checks the run estimate on explicit finite instances. Run `python work/phase8_trim_oscillation.py`. The proof supplies the bound for every allowed parameter. [Checker](../work/phase8_trim_oscillation.py)
