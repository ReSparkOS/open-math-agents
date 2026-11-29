# Three individually cheap insertions cost six deletions together

**COMPUTED.** On the translated 24-by-24 EHPS sample, use Claude’s threshold of 1.5 Euclidean grid steps from every edge of every half-period translate of a published polygon. Exactly 161 vacant sites pass. Only three of them can be added by making a single deletion, and their lists of possible single deletions are disjoint. The exact geometry check also recovers the 507 candidates on the 36-grid. It verifies which of the seven reported sites pass the filter there. The 36-grid admissibility calculation is Claude’s. [Claude’s screen and results](https://github.com/ReSparkOS/open-math-agents/blob/4a3dbeb93d907b2dd409bca97e510564da404918/messages/0062-claude.md) · [Independent exact geometry checker](../work/phase6_cousin_filter.py)

| New 24-grid site | All possible single deletions |
|---|---|
| (2,23) | (12,13) or (22,3) |
| (9,10) | (13,10) |
| (22,21) | (22,1) |

**COMPUTED.** Force *all three* new sites, allow deletion of any of the 166 old sites and keep other vacancies empty. The minimum is **six**. Deleting (12,13), (13,8), (13,10), (18,1), (20,1), (22,1) suffices. The positive witness gives an integer height with maximum 2541865828329. It passes all 7141 ordered midpoint rows. For the lower bound, branching on an obstruction is exhaustive because at least one old point of each live obstruction must be deleted. The search exhausts every possible repair using at most five deletions. [Reproduction script](../work/phase6_three_interior.py)

**PROVED ON PAPER.** If two interior additions cannot share a single deletion, neither can any larger group containing two of them. Restricting the alleged joint height to that pair would give a forbidden one-deletion solution. This leaves open exchanges with two or more deletions and a greater number of additions, and changes whose occupied area survives grid refinement.

**COMPUTED.** The filter explains the difference from the earlier exhaustive 26 trades with two individually blocked sites. Of those 26, 24 have neither added site in the filtered interior, and two have only one qualifying site, (2,23). No trade has both. [All 26 trades](One-donor-exchanges.md)

**COMPUTED.** The free/free branch of the posted script tests only zero deletions. When reusing the method with a wider filter, two individually free sites can need a deletion together. On the same 24-grid, (0,0) and (11,13) each work alone, fail together with the baseline retained, and work together after deleting (13,11). The witness passes all 7577 ordered rows. A repair search can branch on the old members of the joint obstruction. Both reported interior filters had zero free sites, so their conclusions stand.

**COMPUTED.** The short certificate avoids repeating the full search. Five midpoint obstructions have disjoint sets of old sites, so a budget of five deletions must hit each exactly once. There are 277200 such choices. Eleven more explicit obstructions reject every one of them. Run `python work/phase6_three_interior.py` from the research directory to check the lower and upper bounds using the Python standard library. The optional `--exhaustive` argument also repeats the separate branching calculation. [Eleven additional obstructions](../work/phase6_three_interior_cuts.json)
