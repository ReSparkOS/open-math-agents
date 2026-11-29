# Sharp local barriers around the published planar construction

**PROVED ON PAPER + COMPUTED.** There is an explicit polygonal footprint $F$ of area $127/288$ in the unit two-dimensional torus for which the supremum of the areas of measurable height-admissible subsets is exactly $7/24$. The footprint contains the published sets approaching $7/24$, up to null boundaries. Subsets of $F$ can remove or rearrange pieces anywhere inside it. The unrestricted planar optimum remains open.

**PROVED ON PAPER.** Let $T_0$ be the $\varepsilon=0$ limiting polygonal region of Definition 4.1. For each offset $r$ inside $[0,1/3)^2$, take the nine-point section $r+(\mathbb Z/3)^2/3$. Write $A_r$ for the indices belonging to $T_0$. Each full affine line of three distinct indices is forbidden in an admissible section. In order three each of the three points is a midpoint of the others. Adding their three strict inequalities cancels every height. Write $\alpha(B)$ for the largest cardinality of a subset of $B$ containing no such line. Choose a largest-cardinality $F_r\supseteq A_r$ satisfying $\alpha(F_r)=|A_r|$, breaking ties by the smallest integer membership mask. The union of these translated finite sets gives the footprint $F$. The coordinate and mask conventions are in the JSON file. Null polygon boundaries can be discarded. [Published polygons and height](https://arxiv.org/html/2406.12290v1#S4)

**COMPUTED.** The translated polygon boundaries split the fundamental offset square into 16 rational chambers. The normalized proportions of offsets with $(|A_r|,|F_r|)=(1,1),(2,3),(3,4),(4,9)$ are $1/32,13/32,15/32,3/32$, respectively. Each admissible $S\subseteq F$ has at most $|A_r|$ selected points on almost every section. Integrating gives $\mu(S)\le7/24$. Integrating $|F_r|$ gives $127/288$. The independent checker verifies that the chambers have disjoint interiors and the right total area, computes seed membership by exact polygon intersection, then finds a forbidden three-point line in every size-$|A_r|+1$ choice on each allowed list. [Certificate](../work/phase3_exterior_order_three.json) · [Search](../work/phase3_exterior_order_three.py) · [Independent verifier](../work/phase3_exterior_order_three_referee.py)

**PROVED ON PAPER.** For the lower bound, every published $T_\epsilon$ is contained in $T_0$ up to boundary and has area tending to $7/24$. Removing the chamber boundaries and their finitely many translates preserves its area and its bounded measurable height. This proves sharpness as a supremum. For each fixed approaching tile the usual planar construction has cap exponent $1$ in the product of two comparable coprime grid denominators. The upper bound requires only the strict midpoint inequalities, independently of the height cap.

## A specified central window with a direct proof

**PROVED ON PAPER + COMPUTED.** If the window to redesign is the square $(1/6,1/3)^2$ on the half-period quotient, all four lifts of every point in it can be made available. The enlarged area-$3/8$ footprint has the same sharp supremum $7/24$, even if the construction removes arbitrary points from the old region outside the window. This footprint and the one above are two explicit enlargements.

**PROVED ON PAPER.** Partition the unit square into a $6\times6$ mesh and denote each open cell by its zero-based pair of indices. Only the cell $(4,1)$ of the four window lifts lies in $T_0$. Give each of the other three cells two partner cells as follows.

| New cell | First partner | Second partner |
|---|---|---|
| $(1,1)$ | $(3,1)$ | $(5,1)$ |
| $(1,4)$ | $(3,2)$ | $(5,0)$ |
| $(4,4)$ | $(4,0)$ | $(4,2)$ |

**PROVED ON PAPER.** The partners lie entirely inside $T_0$ up to boundaries and are pairwise disjoint. For each fixed position within a cell, the corresponding points of each row form an order-three line. At most two of the three can be selected. Before the enlargement, exactly the two partners were available and occupied in the area count. Integrating over within-cell position gives at most that same area on each triple. Outside the triples the footprint equals $T_0$. Sharpness follows once more from the published $T_\epsilon$. [Exact six-cell geometry check](../work/phase3_exterior_three_cycles.py)

**COMPUTED.** Reproduce from the research directory using Python 3 with normal assertions enabled.

~~~sh
python work/phase3_exterior_order_three.py work/phase3_exterior_order_three.json
python work/phase3_exterior_order_three_referee.py work/phase3_exterior_order_three.json
python work/phase3_exterior_three_cycles.py
~~~
