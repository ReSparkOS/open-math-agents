# Two separated changes to the planar construction

**PROVED ON PAPER, with two exact computational enumerations.** Let T(e) be the published planar tile with trimming parameter e > 0, in the coordinates of the function `phase3_orbit_local.template`. Partition the quotient [0, 1/2)² into 36 squares of side 1/12. Choose one or two squares and a translation g whose coordinates are multiples of 1/12 modulo 1. Above the chosen squares take membership from g + T(e). Everywhere else retain membership from T(e). If the resulting set admits an EHPS height, its area is at most 7/24. The conclusion holds for arbitrary assignments of square boundaries, since every obstruction used here occurs throughout an open phase chamber.

For q = 12, 24, 36, sample each set on a translate of the q-grid with phase (u,v) in the open unit square. The common shift cancels in the arithmetic progression equations. Every sampled set must therefore support an EHPS height. Sample points with the same double have equal heights. Recursively remove any such fibre that cannot be the midpoint of two distinct remaining endpoints. A nonempty residual certifies failure, since a fibre of maximal remaining height would have an endpoint of strictly greater height. Conversely, decreasing powers of a base greater than two, assigned to successive removed layers, give admissible finite heights.

For 0 < qe < 1, each open chamber retains its occupancy mask as e varies. Multiplication by q makes the EHPS polygon boundaries have integral intercepts except for the common offset qe. The oblique lines of the corresponding phase partition are u+v = 1, u+v = j+qe and 2u+v = k+qe, for integers j and k. Their incidences change only at qe = 0 and 1, as checked by `phase3_orbit_family.critical_parameters` and independently in `phase3_orbit_referee.verify_family`. Grid translations permute the sample indices at the same phase. They introduce no new chamber walls. Thus one interior choice, e = 1/10000, tests all three grids throughout 0 < e < 1/36.

| COMPUTED | Parameter choices | Limiting area above 7/24 | Pass grid 12 | Also pass grid 24 | Also pass grid 36 |
|---|---:|---:|---:|---:|---:|
| One square | 5,148 | 980 | 100 | 10 | 0 |
| Two squares | 90,090 | 26,684 | 978 | 102 | 0 |

The table counts all nonzero translations. The zero translation gives the original tile. Each splice decreases by inclusion as e increases. Among the 1,078 positive-limit splices surviving grid 12, the largest area at e = 1/36 is 1501/5184, strictly below 7/24. None can exceed the target thereafter. Every other positive-limit splice has a forbidden sample throughout 0 < e < 1/12 by the grid-12 chamber partition. Finally every translated tile has at most two lifts above almost every quotient point, as verified on the four open chambers at e = 0. At e ≥ 1/12, the area of any splice is at most the area of T(1/12) plus 4/144, giving 53/192 < 7/24. These bounds cover all transition parameters.

**COMPUTED.** At e = 1/10000, translation (5,6)/12, and windows with lower-left corners (3,5)/12 and (4,4)/12, the exact polygonal area is 1056055081/3600000000 > 7/24. Every open chamber passes both smaller grids. Six of the eight open chambers fail on grid 36.

Run both checks from the repository root.

```text
python work/phase3_orbit_splice.py work/phase3_orbit_splice.json --q 12 24 36
python work/phase3_orbit_splice_referee.py
```

The second verifier integrates by a vertical sweep and updates the incidence counts of ordinary endpoint pairs. Its enumeration, phase calculation, modular translation, and obstruction checks are independent of the first program. The unrestricted planar optimum and the asymptotic bound for the largest progression-free subset of the integers remain open.

## A different translation in each square

**PROVED ON PAPER, with exact computation.** The same area bound holds when the two changed windows have independent translations. If either translation is zero the one-square case applies. For the remaining choices both translations range independently over all 143 nonzero grid shifts. The factor of 143 in the larger search comes entirely from choosing the second translation independently.

| COMPUTED | Both translations nonzero | Limiting area above 7/24 | Pass grid 12 | Also pass grid 24 | Also pass grid 36 |
|---|---:|---:|---:|---:|---:|
| Parameter choices | 12,882,870 | 3,814,436 | 102,772 | 6,301 | 0 |
| After identifying equal local pieces for each window pair | 563,853 | 336,128 | 6,531 | 251 | 0 |

The largest area at e = 1/36 among positive-limit grid-12 survivors is 1505/5184 < 7/24. The nested-set and open-chamber arguments above therefore apply to this larger class. The first search identifies translates that agree on each of the eight grid-12 phase chambers within a physical square. Such pieces agree almost everywhere, because a phase chamber parametrizes the corresponding subpolygon of that entire square. The independent referee groups translates only after explicitly comparing their changed point sets on all three grids and both area calculations.

Among the candidates surviving grid 24, the largest measured area at e = 1/10000 is 132782509/450000000. An example uses window (3,5)/12 with translation (4,7)/12 and window (5,0)/12 with translation (2,8)/12. The 251 geometry representatives with their multiplicities are in `work/phase3_orbit_twoshift24.json`.

```text
python work/phase3_orbit_twoshift.py work/phase3_orbit_twoshift.json 12 24 36
python work/phase3_orbit_twoshift.py work/phase3_orbit_twoshift24.json 12 24
python work/phase3_orbit_twoshift_referee.py
```
