# Sharp side-six test for the quarter-shifted stack with a nested quadratic height

**PROVED ON PAPER + COMPUTED.** Offer the untrimmed EHPS planar tile in the lower vertical half of the unit cube and its translation by (−1/4,0) in the upper half. Prune it by any measurable process. If its height on ordinary representatives is

    h(x,y,z) = A(x+y+z)² + A′(x+y)² + B(x mod 1/2)²,     A,A′,B > 0,

and satisfies h(X)+h(Z)−2h(Y) ≥ ‖X−Z‖² for all torus midpoint rows, then its volume is at most **95/576**. The bound is sharp if one tests only rows whose three points belong to one common translate of the side-six grid. For balanced coefficients with 1/2 ≤ A/B,A′/B ≤ 3/2 the stronger upper bound **271/1728** falls below the three-dimensional record threshold (7/24)^(3/2). Arbitrary prunings can choose different masks at different phases.

**PROVED ON PAPER.** On a translated six-grid let (u,v,w)/6, with 0<u,v,w<1, be the common phase and i=(i₁,i₂,i₃) the integer grid index. The eight horizontal phase chambers each have area 1/8 in (u,v), and w ranges over (0,1). They fix the offered sites. Boundaries have zero measure. The height at (i+(u,v,w))/6 multiplied by 36 is the sum of three weighted squares (e+α)². The three respective values of e are i₁+i₂+i₃, i₁+i₂ and i₁ mod 3, and the values of α are u+v+w, u+v and u. Thus each of the three midpoint differences is affine in the phase. For fixed coefficients its extrema on a phase prism lie at prism vertices.

**PROVED ON PAPER.** Cover the positive coefficient cone by triangles after scaling its largest entry to one. To forbid a row with distinct endpoints, it suffices to check that its height gain is nonpositive at all choices of a triangle vertex and a prism vertex. Interpolation in the two variables proves nonpositivity throughout. The endpoint cost is strictly positive. A coset of a subgroup of order three cannot be fully occupied, because its cyclic midpoint rows sum to a contradiction. For two sites with the same double, the two repeated-endpoint rows force equal heights. Unless their z and their ordinary x+y agree, equality holds only on a set of phases of measure zero when the three coefficients are positive. This last assertion follows first from the coefficient of w and then the coefficient of v in the height difference. These arguments yield forbidden pairs and triples in each chamber.

**COMPUTED.** Let U be an upper bound on the sum of the eight chamber capacities. For the six orders of coefficients, listed largest to smallest, the integer bounds are as follows. Dividing by 1728 = 8·6³ gives bounds on volume by averaging over the common phase.

| Order | Coefficient triangles | U |
| --- | ---: | ---: |
| A, A′, B | 1 | 278 |
| A, B, A′ | 1 | 277 |
| A′, A, B | 1 | 285 |
| A′, B, A | 1 | 284 |
| B, A, A′ | 1 | 285 |
| B, A′, A | 11 | 285 |

**COMPUTED.** The upper verifier uses SciPy to propose cover sizes and dual weights. It certifies each upper bound by forcing a site either present or absent and checking scaled integer edge packings at the leaves. If at most k further deletions are permitted, nonnegative integer edge weights with total greater than k times the largest vertex load give a contradiction. This last comparison uses integer arithmetic. Failure of the proposed upper bound causes the checker to fail. The pencil of weights at every vertex here uses small integers inside the int64 arithmetic range; masks and packing certificates use Python integers. The balanced coefficient box has bounds 32, 33, 36, 34, 33, 33, 36, 34 in chamber order. [Upper checker](../work/phase8_stack_nested_rows.py) · [Exact phase chambers](../work/phase8_stack_phase_chambers.py) · [Order-three and fibre edges](../work/phase8_stack_six_search.py)

**COMPUTED.** For (A,A′,B)=(100000,10000000,1000), the companion checker gives eight explicit masks of cardinalities 33, 34, 37, 36, 33, 36, 39, 37. It directly checks every midpoint row with exact rational arithmetic at every phase-prism corner, including the repeated-endpoint rows. Affineness gives the same inequalities throughout the prism. This attains U=285 for the side-six test. The union of the eight choices fails across different six-grid translates. On a twelve-grid with common shift (1/7,2/11,3/13)/12, the grid indices (1,10,6), (4,6,9), (7,2,0) give a preserved midpoint row with height gain −16597927346000/12012² and endpoint cost 136272136/12012². All three points lie strictly inside their chambers. These heights are bounded independently of the grid for this experiment. The failed union gives no admissible construction or lower bound on r₃(N). [Independent witness and counterexample checker](../work/phase8_stack_nested_witness.py)

Reproduce with Python 3. The first two commands use NumPy and SciPy. The last uses only the standard library.

    python work/phase8_stack_nested_rows.py --global
    python work/phase8_stack_nested_rows.py --box 1 3 2 --prove
    python work/phase8_stack_nested_witness.py
