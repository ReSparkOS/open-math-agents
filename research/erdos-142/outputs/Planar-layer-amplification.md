# An unrestricted planar area bound of 166/441

**PROVED ON PAPER + COMPUTED.** Every measurable subset S of the planar torus that admits a real height strictly convex on distinct-endpoint modular midpoint rows satisfies

    area(S) ≤ 166/441.

This improves the seven-square bound 19/49 by 5/441 and the three-layer bound 8/21 by 2/441. The standard construction gives areas arbitrarily close to 7/24. The remaining gap between the upper bound proved here and that lower bound is 299/3528. No regularity of the height is needed. The argument applies to a candidate that replaces any part or all of the published construction. [Three-layer theorem and independent checkers](Three-layer-planar-upper-bound.md) · [Published construction](https://arxiv.org/html/2406.12290v1#S2)

**PROVED ON PAPER.** The group of 21-by-21 grid shifts is the product of H = (ℤ/7)² and V = (ℤ/3)² by the Chinese remainder theorem. On a translated grid, for each of the nine tags v in V count the sites of S on the corresponding H-layer. Each count is at most 19. Mark the tags at which it is exactly 19.

Three marked tags cannot lie on an affine line in V. Such a line has three points, and the union of its three H-layers is a translate of H × ℤ/3. Three marked tags would give an admissible subset of size 57 on that translate, contrary to the [computer-assisted 56-point upper bound](Three-layer-planar-upper-bound.md).

A set of tags with no three on a line has at most four points in V. Indeed, five tags determine ten unordered pairs. There are four directions. The pairs of any fixed direction must be disjoint, since two such pairs meeting a common tag would give three on a line. Five tags therefore give at most two pairs per direction and at most eight in total. This contradicts the count of ten. Consequently at most four H-layers can have 19 points. Each other layer has at most 18. The translated grid contains at most 4·19 + 5·18 = 166 points of S. Averaging over translations gives 441·area(S) ≤ 166. This does not assert that any 166-site configuration exists.

**PROVED ON PAPER + COMPUTED.** The same argument gives a simpler independent upper bound 17/45. Use (ℤ/5)² in place of H. Its single-layer maximum is 10, and its three-layer maximum is 29. No more than four out of nine layers can reach 10, so every 15-by-15 translated grid contains at most 4·10+5·9=85 points. [75-site calculation and explicit lower witness](Five-square-three-layers.md)

**COMPUTED.** The elementary last step is separately reproducible. The checker enumerates all 512 subsets of the nine tags, verifies the four-point maximum, and checks the counts and fractions above. The linked three-layer certificates supply the finite hypotheses.

~~~sh
python work/phase7_layer_amplification.py
~~~
