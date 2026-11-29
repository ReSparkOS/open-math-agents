# Exact additions to the translated planar grids

**COMPUTED.** Keep every point of the published planar template sampled with phase (1/7, 2/11) and epsilon 1/10000. On a grid of side q, site (i,j) represents ((i+1/7)/q, (j+2/11)/q). Write c for the sum of its two coordinates modulo 1. Allow additions only in the designated band. At each of the three sizes, there is a unique largest extension in each band.

| q | Original points on whole grid | Wide band, 1/3 ≤ c < 5/6 | Narrow band, 5/8 ≤ c < 19/24 |
|---:|---:|---:|---:|
| 24 | 166 | 36 → 50 (+14) | 18 → 30 (+12) |
| 36 | 375 | 81 → 101 (+20) | 45 → 63 (+18) |
| 48 | 668 | 144 → 170 (+26) | 69 → 91 (+22) |

**PROVED ON PAPER.** Let B be the occupied baseline and let E consist of the vacant sites in the band that are individually admissible when added to B. Restricting a height to a subset preserves its midpoint inequalities. Thus every admissible extension of B adds only points of E. If B ∪ E itself admits a height, it contains every feasible extension and certifies both optimality and uniqueness. The same argument works in any smaller band by restriction.

**COMPUTED.** At all three sizes the entire set E passes a direct integer-height check. The generator tests each vacant site by peeling quotient classes. For the upper bound, a nonempty remaining core supplies each occupied class with a midpoint row whose two distinct endpoints remain in the core. In a class of maximal height that row contradicts the strict midpoint inequality. For the lower bound, assign the classes removed at stage t the height 3^(L−1−t), with L stages starting at t=0. The referee explicitly evaluates the height inequalities. The heights serve as finite witnesses. Their growth has no certified polynomial bound.

**COMPUTED.** On the 48-grid's narrow band, the 22 additions split into eight along a diagonal, seven along a row, and seven along a column. Each of the other 293 vacant band sites is impossible even by itself with B fixed. An independent coordinate checker verifies the exhibited edge pattern at q = 72 and 96, giving 32 and 42 additions respectively. These two larger examples give lower bounds. A union of three grid lines contains at most 3q points, so additions confined to those lines contribute at most 3/q to the area fraction. These computations leave the continuum bound and the optimum with deletions open.

**COMPUTED.** A separate exchange check used the 36 sites with 6 ≤ i,j ≤ 11 on the same 24-grid. Eight can be added individually. Three others each need exactly one old point removed, and their unique donors differ. The remaining 25 require at least two removals. No pair of individually blocked sites in this window can share a single deletion. This argument concerns only that window.

### Reproduce the certificates

Run from the research directory with Python and NumPy installed.

```sh
python work/phase6_wide_extension.py work/phase6_wide_extension24.json --q 24
python work/phase6_wide_extension.py work/phase6_wide_extension36.json --q 36
python work/phase6_wide_extension.py work/phase6_wide_extension48.json --q 48
python work/phase6_wide_referee.py work/phase6_wide_extension24.json
python work/phase6_wide_referee.py work/phase6_wide_extension36.json --warm work/phase6_warm36.json
python work/phase6_wide_referee.py work/phase6_wide_extension48.json
python work/phase6_narrow_edge.py work/phase6_narrow_q48_witness.json
python work/phase5_shared_donor.py --brute
```

The two starting configurations include membership and quotient ranks. The 36-grid uses an array of rank triples. The 48-grid uses the dictionary format from Claude's band job. [36-grid wide witness](../work/phase6_warm36.json) · [48-grid narrow witness](../work/phase6_narrow_q48_witness.json)
