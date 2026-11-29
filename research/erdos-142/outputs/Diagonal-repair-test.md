# Where the apparent gains went

**PROVED ON PAPER + COMPUTED.** Partition the half-period quotient of the planar torus into 36 squares of side $1/12$. In two chosen squares replace the published tile, on all four lifts, by two independently translated copies. Use translations on the $1/12$ grid. Among the $12{,}882{,}870$ choices with both translations nonzero, $6{,}301$ had limiting area above $7/24$ and passed every phase of the 12- and 24-grid height tests at trimming $\varepsilon=1/10000$. For each of those $6{,}301$, **every measurable admissible subset of its untrimmed footprint has area at most $7/24$**. Deletions may be made anywhere and heights may be completely redesigned. The same bound applies at every positive trimming parameter since those footprints are subsets of the respective untrimmed ones. [Enumeration of the candidate class](Two-window-translations.md) · [Published construction](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER.** There is one direction that explains all these cases. For a footprint $F$, let $f(t)$ be the length of its intersection with the diagonal $x+y=t\bmod 1$, measured in the $x$ coordinate. Each such diagonal is a translated circle. Every admissible subset has length at most $1/2$ there by the circle theorem. Fubini gives the area upper bound $\int_0^1\min(f(t),1/2)\,dt$. Any excess over $1/2$ on one diagonal must be deleted on that same diagonal. Admissibility can impose further restrictions even below that threshold. [Circle theorem in Lean](CircleHeightOptimum.lean) · [Reflection obstruction for partially filled slices](Circle-reflection-obstruction.md)

**COMPUTED.** All 251 representatives covering these parameter choices gave a diagonal upper bound of exactly $7/24$. Of the representative footprints, 246 had untrimmed area $169/576$ and five had area $85/288$. The forced deletions therefore equal the entire apparent surplus of $1/576$ or $1/288$. The value of the upper bound alone makes no assertion that an admissible subset of that area exists in each footprint. The family of survivor representatives is indexed by their local pieces at positive trimming. [Input geometries and multiplicities](../work/phase3_orbit_twoshift24.json) · [Exact per-geometry results](../work/phase3_splice_independent_bounds.json)

**COMPUTED.** Two implementations agreed exactly on every area and upper bound. One clips the original polygons to the changed squares, triangulates them and projects triangle area onto the circle. The other intersects the defining inequalities directly with each diagonal. In the second implementation the profile is affine between consecutive multiples of $1/24$. The polygon boundaries lie on $x=i/12$, $y=j/12$, $x+y=k/12$ and $2x+y=l/12$, and intersect at diagonal values on that grid of denominator 24. Values at the interior thirds determine each affine piece. Both methods integrate through any interior crossing of $1/2$ using exact fractions. [Polygon implementation](../work/phase3_splice_slices.py) · [Independent interval implementation](../work/phase3_splice_diagonal_referee.py)

## A third independently changed window

**COMPUTED.** For each of the 251 seed representatives, choose any of the other 34 squares and any of 143 nonzero translations. The acceptance test required an untrimmed diagonal upper bound strictly above $7/24$ followed by feasible midpoint heights on every phase at grid sizes 12, 24 and 36 at $\varepsilon=1/10000$. A positive continuum margin was a necessary condition for this construction. Finite-grid feasibility was a further necessary condition.

| Starting geometries | Extensions tested | Diagonal upper above $7/24$ | Passed grid 12 | Also passed grid 24 |
|---|---:|---:|---:|---:|
| Largest positive-trimmed area among the representatives | 4,862 | 1,368 | 37 | 0 |
| All 251 representatives | 1,220,362 | 244,228 | 14,541 | 0 |

**PROVED ON PAPER + COMPUTED.** This rules out improving the record at the tested trimming parameter by taking any of these third-window extensions intact. The counts include a configuration once for each seed and extension that generates it. An upper bound above $7/24$ alone permits unsuccessful examples. Three-window settings with a different starting pair, or taking an arbitrary subset of a three-window footprint that failed a height test, remain open. No bounded height or new lower bound resulted. [Third-window search](../work/phase3_third_window.py) · [Exact counts](../work/phase3_third_all.json)

## Reproduce

**COMPUTED.** The independent third-window referee reconstructs diagonal lengths and tests midpoint feasibility with an endpoint-incidence calculation. It reproduced both rows of the table, including the zero in each final column. [Independent third-window referee](../work/phase3_third_window_referee.py)

**COMPUTED.** Run from the research folder. Both diagonal implementations emit the same JSON rows in the same order.

~~~sh
python work/phase3_splice_slices.py --survey work/phase3_orbit_twoshift24.json triangles.json
python work/phase3_splice_diagonal_referee.py work/phase3_orbit_twoshift24.json --out intervals.json
python -c "import json; assert json.load(open('triangles.json')) == json.load(open('intervals.json'))"
python work/phase3_third_window.py work/phase3_orbit_twoshift24.json extensions.json --all
~~~
