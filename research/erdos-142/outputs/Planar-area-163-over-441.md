# A planar area upper bound of 163/441

**PROVED ON PAPER + COMPUTED.** Let $S$ be a Haar-measurable subset of the unit planar torus, with normalized Haar area. Suppose $h:S\to\mathbb R$ satisfies $h(x)+h(z)>2h(y)$ for every $x,y,z\in S$ with $x+z=2y$ modulo one and $x\ne z$. Then

$$
\mu(S)\le \frac{163}{441}.
$$

The height may be unbounded and need not be measurable. The quantitative EHPS midpoint inequality implies this strict condition. Their construction approaches $7/24$, leaving a gap of $275/3528$ between the two bounds. The finite capacities and the planar supremum could be smaller than their respective upper bounds proved here. [EHPS, Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2)

## The three-layer bound of 55

**COMPUTED.** A later independent referee regenerated the partner list from the seven-by-seven catalogue and checked the short-first-layer search with a separate program. All three candidate counts in this note were reproduced with zero accepted. [Independent 56-point exclusion, code and full run](Independent-56-point-exclusion.md)

**PROVED ON PAPER.** Write $H=(\mathbb Z/7)^2$ and $G=H\times\mathbb Z/3$. Within a finite set, call a point *exposed* if it is the midpoint of no two distinct remaining points. A highest point must be exposed. Conversely, if deleting exposed points empties the set in $L$ rounds, give a point deleted in round $r$ height $3^{L-r}$, counting rounds from 1. Every strict midpoint row has an endpoint removed before its middle, so these heights satisfy every row. A nonempty remainder certifies infeasibility by taking a highest point in it.

**COMPUTED.** Every admissible subset of $H$ has at most 19 points. The 19-point sets have 89 types up to affine automorphisms, giving 8,742,384 labeled masks. Exactly 217,728 labeled masks contain an exposed origin. The earlier 57-point exclusion for $G$ forced three 19-point layers and rejected all 2,307 triples surviving its first two removals. An independent search regenerated both its 50 opposite pairs and its 2,307 triples, with multiplicities. [Seven-square bound and size-20 audit](Torus-height-and-slices.md#the-sharper-seven-by-seven-section) · [57-point proof and catalogue checks](https://github.com/ReSparkOS/open-math-agents/blob/b675a625b4db337cd9b729c6d655af134a189176/research/erdos-142/outputs/Three-layer-planar-upper-bound.md)

**PROVED ON PAPER.** It remains to exclude 56, which forces layer sizes $19,19,18$. Translate a highest point to the origin of layer $A$. Choose a 19-point layer $B$ among the other two and call the last one $C$. After one common linear change of the $H$-coordinates, write $B=B_0+t$ for a catalogue representative $B_0$, and define $D=-C-t$. Thus $C=-D-t$. The offset $t$ parametrizes the actual pair of layers and ranges over all 49 possibilities. Since the origin in $A$ is exposed, $B_0\cap D=\varnothing$.

The coordinates in $A$ without a cross-layer midpoint row form

$$
J(B_0,D)=\{u\in H:B_0\cap(2u+D)=\varnothing\}.
$$

**COMPUTED.** In both sizes of $D$, every permitted pair has $J=\{0\}$. Hence, after deleting zero, the next removal must come from $B$ or $C$. The following table counts candidates after choosing the first two removals. Different choices may give the same candidate.

| Size of first layer $A$ | Layer of second removal | Opposite pairs $(B_0,D)$ | Full-group candidates checked | Admissible |
|---|---|---:|---:|---:|
| 18 | Either 19-point layer, exchanged by tag negation | 50 | 794,723 | 0 |
| 19 | The other 19-point layer $B$ | 84,268 | 9,335,721 | 0 |
| 19 | The 18-point layer $C$ | Same 84,268 | 3,492,046 | 0 |

**PROVED ON PAPER.** If the second removal is $b=b_0+t\in B$, its internal exposure requires $b_0$ to be exposed in $B_0$. Its cross-layer rows require $A\setminus\{0\}$ to avoid $2b-C=D+2b_0+3t$. If the second removal is $c=-d_0-t\in C$, then $d_0$ must be exposed in $D$, and $A\setminus\{0\}$ must avoid $2c-B=-B_0-2d_0-3t$. These conditions permit every possible second removal, including choices tied in height.

### What the independent checks cover

**COMPUTED.** For the 18-point first layer, the search used the 50 opposite pairs already recovered by both 57-point enumerators. In each of 3,136 domains it enumerated all admissible 18-point masks containing an exposed zero. Fixing a second internally exposed site makes the two midpoint exclusions reflection matchings. Their union consists of paths and cycles, allowing exact enumeration of the remaining sites. Each of the resulting 794,723 candidates was checked by forming coordinatewise midpoints of distinct endpoints directly in $G$. The fixed-domain enumerator also passed direct small-domain comparisons for target size 18. These comparisons test the enumerator; the full 18-point-first row of the table has one exhaustive implementation. [18-point-first search](../work/phase7_short_high.cpp) · [Fixed-domain enumerator and checks](../work/phase7_fixed_allowed.cpp) · [Full run output](../work/phase7_short_high.out)

**COMPUTED.** For the 19-point first layer, the primary program generated the 84,268 partners by enumerating all admissible 18-subsets in each representative's complement. It screened the 217,728 possible first layers and applied full-group peeling. A second implementation took the 89 representatives and the primary partner file as its inputs. It rebuilt the anchored first layers, checked partner uniqueness, exposed sites and the singleton-hole condition, and grouped the 18-point masks into 11,486 affine types. It matched a 12-bit prefix of each anchored mask against forbidden coordinates, tested the remaining bits directly and checked the physical cross-layer rows. Both branch counts and both zero outcomes agree. This second implementation uses the supplied partner list; completeness of that list comes from the primary fixed-domain enumeration. [Primary search](../work/phase7_three_mixed56.cpp) · [Independent join](../work/phase8_mixed56_join.cpp) · [Primary output](../work/phase7_three_mixed56.out) · [Independent output](../work/phase8_mixed56_join.out)

## Why the nine layers lose at least eight sites

**PROVED ON PAPER.** A translated $21\times21$ grid has 441 sites. By the Chinese remainder theorem its shifts form $H\times V$, where $V=(\mathbb Z/3)^2$. For each tag $v\in V$ write $n_v$ for the occupied sites in its $H$-layer and $e_v=19-n_v\ge0$. The three layers above any affine line in $V$ form a translate of $G$. Their combined count is at most 55, so the deficiencies on that line sum to at least $3\cdot19-55=2$.

If every tag has a positive deficiency, the total is at least nine. Otherwise choose a tag $z$ with $e_z=0$. The four lines through $z$ partition the other eight tags into four disjoint pairs. Each pair has combined deficiency at least two. Thus the total deficiency is at least eight, and each translated grid contains at most $9\cdot19-8=163$ points of $S$. Integrating that count over translations gives $441\mu(S)$, since each translated indicator has integral $\mu(S)$. This proves the area bound.

**COMPUTED.** At total deficiency eight, the line inequalities allow precisely two multisets. One contains a zero and eight ones (9 labelings). The other contains two zeros, six ones and one two (36 labelings). For the first profile, four lines attain 55 with layer counts $19,18,18$. For the second, six lines attain 55 that way and a seventh has $19,19,17$. These are possibilities for the tag counts; attainability also requires compatible heights across the grid. [Exact tag-profile checker](../work/phase8_tag_deficits.py)

## Reproduction

Run the following from the repository's `research/erdos-142` directory in a POSIX shell with GCC or Clang supporting the GCC bit-count builtins, and Python 3. The compiled programs and regenerated certificates go into a temporary directory. All C++ and Python dependencies for these commands are in `work/` or their standard libraries.

~~~sh
set -eu
audit=$(mktemp -d)
cxx=${CXX:-g++}
build() {
    "$cxx" -O3 -std=c++17 "work/$1.cpp" -o "$audit/$1"
}

build phase7_seven_intersections
"$audit/phase7_seven_intersections" --classify "$audit/orbits.txt"
build phase7_seven_catalogue_referee
"$audit/phase7_seven_catalogue_referee" "$audit/orbits.txt"

build phase7_three_layers
"$audit/phase7_three_layers" "$audit/orbits.txt" "$audit/opposites.txt" "$audit/triples.txt"
build phase7_three_layers_referee
"$audit/phase7_three_layers_referee" "$audit/orbits.txt" "$audit/opposites.txt" "$audit/triples.txt"

build phase7_fixed_allowed
"$audit/phase7_fixed_allowed"
build phase7_short_high
"$audit/phase7_short_high" "$audit/opposites.txt"

build phase7_three_mixed56
"$audit/phase7_three_mixed56" "$audit/orbits.txt" --cache "$audit/partners.tsv"
build phase8_mixed56_join
"$audit/phase8_mixed56_join" "$audit/orbits.txt" "$audit/partners.tsv"

python3 work/phase8_tag_deficits.py
~~~

**COMPUTED.** The catalogue referee checks all 30 one-point extensions of each 19-site representative and exhausts the two-exposed-site normalization of the 19-site catalogue. The three-layer referee regenerates the opposite pairs and the 57-point candidates before comparing them with the freshly generated files. The last three finite searches should report the candidate counts in the table, with zero accepted. The tag checker should finish with $163/441$ and $275/3528$.
