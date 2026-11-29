# Exact side-six tests for two quarter-translated planar tiles

**PROVED ON PAPER + COMPUTED.** Consider the two planar tiles offered at opposite vertical halves in the [stacking experiment](Stacking-planar-slices.md#an-explicit-maximizer-for-the-repeated-endpoint-tests). Lower layers use the limiting EHPS tile \(T_0\); upper layers use \(T_0-(1/4,0)\). One necessary condition for the nested height allows at most one of the two opposite vertical choices at any planar doubled base. Enforce this throughout. On one common translated \(6^3\) grid at a time, the sharp phase-averaged capacity is \(293/1728\) when only order-three lines are also forbidden, and \(97/576\) when every modular row must admit a compatible height. The latter height is free to vary between phases. This gives continuum upper bounds for this experiment and finite witnesses to the limits of these particular tests. Neither collection of finite witnesses certifies a continuum height.

## What is counted

**PROVED ON PAPER.** Sample \(((i+u)/6,(j+v)/6,(k+w)/6)\) with \(0\le i,j,k<6\). The available points have the same labels throughout the interior of each of eight horizontal phase triangles, each of area \(1/8\). The vertical phase does not change the labels apart from a null boundary. The [phase checker](../work/phase8_stack_phase_chambers.py) intersects rational half-planes, reconstructs both planar masks and signs every wall at every triangle vertex.

**COMPUTED.** The columns give the best counts on each grid. The shared opposite-layer restriction applies in every column.

| Phase label | Opposite-layer restriction alone | After excluding order-three lines | After enforcing all height rows |
|---|---:|---:|---:|
| 000 | 33 | 33 | 33 |
| 010 | 36 | 36 | 36 |
| 011 | 39 | 39 | 39 |
| 021 | 39 | 38 | 37 |
| 111 | 33 | 33 | 33 |
| 121 | 36 | 36 | 36 |
| 122 | 39 | 39 | 39 |
| 132 | 39 | 39 | 38 |

**PROVED ON PAPER.** Write each point as a base in \(\mathbb F_3^3\) with a parity tag in \(\mathbb F_2^3\). Occupied tags in one base must have equal heights by the two repeated-endpoint rows. Every nontrivial row uses three different bases on an affine line. Its two endpoints must have the same parity; the middle may have any occupied parity. A highest base can be deleted only if no opposite pair of bases shares a tag through it. Iteratively delete such bases. A nonempty remainder supplies a contradiction at a highest base; if the procedure empties the grid, assign descending powers of three to successive removed groups. Every distinct-endpoint row then has one endpoint with height at least three times the middle height. Ties are respected. After positive scaling this height also gives unit squared-distance gain, since there are finitely many rows. This proves exactness of the deletion test for a fixed grid.

**COMPUTED.** For each opposite pair of layers, the checker lists every subset meeting the vertical restriction at each of the nine planar bases. The elementary capacity is the sum of the larger of the two list sizes. In phases 021 and 132 there are 16 ways per layer pair to attain its maximum. The checker exhausts all \(16^3=4096\) joint choices at size 39 in those phases. In phase 021 it also exhausts 184,320 size-38 choices, allowing a single deletion in any of the three pairs. Explicit lower witnesses meet the displayed counts in all eight phases. The Python verifier directly evaluates the recovered height on every physical midpoint row of each lower witness. A separate C++ implementation reproduces the upper exclusions and finds matching witnesses. A third run using integer ranks and Boolean site indicators agreed on the last column.

From the research directory, run:

~~~sh
python work/phase8_stack_six_certificates.py
~~~

The [standard-library certificate](../work/phase8_stack_six_certificates.py) verifies both columns. To rerun the separate [C++ search](../work/phase8_six_layer_ranks.cpp), compile with a C++17 compiler and bit-count builtins, then pass the two decimal masks from the phase checker followed by `2`. For phase 021 the two masks are `7635664896 52196384`; for 132 they are `3340568576 1864176`. [Fixed nested-weight experiment](Quarter-stack-nested-side-six.md)
