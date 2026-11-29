# How far the twelve quarter-grid sites can be thickened

**PROVED ON PAPER.** For the twelve-site three-dimensional witness below, the largest common side length of admissible centered open cubes is exactly $1/8$. Their volume is $3/128$. Even if the twelve boxes have independently chosen widths in all three directions, centered rectangular boxes have total volume at most $5/32$. The 3D record threshold is $(7/24)^{3/2}$ and the exact squared gap is $(7/24)^3-(5/32)^2=11/27648>0$. The rectangular upper bound also covers the varying horizontal slices described below. Arbitrary subsets of the twelve cells are a separate optimization.

Index the cells by $(i,j,k)\in(\mathbb Z/4)^3$. The six horizontal index pairs and their retained vertical indices are

| $(i,j)$ | $(0,2)$ | $(0,3)$ | $(1,0)$ | $(1,1)$ | $(2,0)$ | $(2,1)$ |
|---|---|---|---|---|---|---|
| $k$ | $2,3$ | $0,1$ | $0,1$ | $0,1$ | $2,3$ | $0,1$ |

Use centers $s_{ijk}=(i,j,k)/4+(\tau,\tau,\tau)$. The finite witness uses $\tau=1/16$ and the usual quarter-cell convention $[i/4,(i+1)/4)$ uses $\tau=1/8$. The containing quarter cells are torus cubes of side $1/4$ about these centers. Both choices give the results below. Distances in the EHPS inequality always use ordinary representatives in $[0,1)^3$. [Original finite witness](../work/phase8_two_piece_quarter.py)

## The sharp side for equal cubes

**PROVED ON PAPER.** Fix either low vertical index $k\in\{0,1\}$ and slice at its center height. The horizontal centers with indices $(0,3),(1,0),(2,1)$ are consecutive quarter-spaced points on the diagonal $y=x-1/4\pmod1$. If the cube side exceeds $1/8$, every center's diagonal interval contains the two points at first-coordinate displacement $\pm1/16$. Together they are six consecutive sites labeled $0,\ldots,5$ of an eight-site cyclic group. Each can be a midpoint of distinct sites in the same set. In order of the middle label, endpoint pairs are $(3,5),(0,2),(1,3),(2,4),(3,5),(0,2)$. The site of greatest height contradicts its own midpoint inequality.

**PROVED ON PAPER + COMPUTED.** At side exactly $1/8$, write each point in the open cube as $u=s_{ijk}+e$, with $|e_l|<1/16$. These open cubes stay inside the representative cube for either value of $\tau$. Put $a=4i+1$, $b=4j+1$, $c=4k+1$. An explicit height is

$$h(u)=\frac{20(a+b+c)^2+12(a+b)^2+10(a\bmod8)^2}{256}+2\lVert e\rVert^2.$$

For any modular row $u+w\equiv2v$, the local vector $e_u+e_w-2e_v$ is a quarter-grid vector with each coordinate of magnitude strictly less than $1/4$. It is zero, leaving a modular row among the centers and an ordinary local midpoint. The local height gain is exactly $\|e_u-e_w\|^2$. On the finite center set there are eight ordered rows with distinct endpoints. Their smallest center height gain, in the displayed physical units, is $285/8>3$, while $\lVert u-w\rVert^2\le3$. On the other twenty ordered rows the endpoint centers coincide and the center height gain is exactly zero. Eight of those rows have a distinct middle center. In all twenty cases $\lVert u-w\rVert^2=\lVert e_u-e_w\rVert^2$. This proves admissibility on the entire open union at equality. The fixed height is bounded, giving the usual cap exponent $2/3$ in the order of a 3D block. [Exact checker](../work/phase8_centered_boxes.py) · [Grid transfer](EHPS-follow-up-and-lift.md)

## Independently sized rectangles and moving slices

**PROVED ON PAPER.** On a horizontal slice at a fixed physical $z$ in one of the two low vertical quarter layers, consider the three cells with horizontal indices $(0,3),(1,0),(2,1)$. Within each allow an axis-parallel rectangle, possibly empty. Its side lengths and vertical support may vary arbitrarily with $z$. The only centering needed is that the horizontal centers of the nonempty rectangles at that $z$ lie on a common diagonal $y=x+d(z)\pmod1$. They may move independently along that diagonal, and $d(z)$ may change with $z$. The other six cells may contain any measurable subsets. This includes independently sized centered boxes and also permits arbitrary vertical shifts inside their respective parent cells. For volume estimates the slice condition need only hold almost everywhere.

On this diagonal, parameterized by its first coordinate with circle length one, the length cut out by a rectangle of widths $u,v$ is $\min(u,v)$. The three rectangles have disjoint interiors. Any measurable admissible subset of this circle has length at most $1/2$. Indeed, sample a translated cyclic grid of $q$ points and choose a highest occupied site. No distinct pair of sampled endpoints symmetric about that site can both occur. The reflection has at most two fixed sites, hence at most $(q+2)/2$ sites can be occupied. Averaging over the grid translation and sending $q$ to infinity proves the length bound. This argument uses only strict gain at distinct endpoints. It also applies to the union of the three diagonal cuts alone.

Thus the sum of the three minimum widths is at most $1/2$. Since both widths are at most $1/4$, each rectangle has area $uv\le\tfrac14\min(u,v)$. The three together have slice area at most $1/8$. Integrating over the two low layers, whose combined vertical length is $1/2$, gives at most $1/16$. The other six cells have total volume $6/64$. The overall bound is $1/16+6/64=5/32$.

**COMPUTED.** Run `python work/phase8_centered_boxes.py` with standard Python. It verifies both coordinate conventions, all center rows and their units, the six-site highest-point obstruction, both volumes, and the squared gap to the record. [Standalone referee](../work/phase8_centered_boxes.py)
