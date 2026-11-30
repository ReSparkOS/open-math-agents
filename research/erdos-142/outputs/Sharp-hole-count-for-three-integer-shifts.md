# Sharp loss from holes in the three-shift overlap graph

**PROVED ON PAPER, with a COMPUTED local certificate.** Let $A\subseteq[0,N)$ be an ordinary integer three-term-progression-free set of size $n$, and fix a positive integer $d$. Write $r=r_3(N)$, $C_q=|\{x\in A:x+q\in A\}|$, and sum over $q=d,5d,25d$. Then

$$
 91\sum_q C_q\le117n+12r,\qquad 91\min_q C_q\le39n+4r.
$$

For an exact maximizer this gives $\min_q C_q\le43n/91$. The proof bounds the mean deficit per site outside a full cube sharply. Further improvements to the final ratio remain possible through the extremal replacement step or through properties of true maximizers. [Local arithmetic certificate](../work/phase24_sharp_face_discharge.py) · [Run log](../work/phase24_sharp_face_discharge.log)

## A sharp geometric inequality

Join the pairs differing by one of $d,5d,25d$. Each color is a matching. Each full cube with these three side lengths is its own connected component of size eight. Delete these components and call the remaining number of sites $m$. If $D$ denotes the total number of missing incident colors, then
$$
 D=3n-2\sum_q C_q\ \ge\ \frac37m.
$$
Equality is possible on an actual integer cap. Delete the vertex 31 from $\{0,1,5,6,25,26,30,31\}$. Only its three original neighbors have a missing color. The ensuing graph has $D=3$ and $m=7$.

For the proof, write $g(x)$ for the number of neighbors of a site and $f(x)$ for the number of occupied square faces through it. Use integer type labels in the following order.

| Type | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(g,f)$ | $(0,0)$ | $(1,0)$ | $(2,0)$ | $(2,1)$ | $(3,0)$ | $(3,1)$ | $(3,2)$ | $(3,3)$ |

Start each site with $14(3-g)$ units. Along an edge with the indicated endpoint types, transfer the given number of units from the lesser to the greater type. All other edge transfers are zero.

| Types | (1,4) | (1,5) | (2,4) | (2,5) | (3,5) | (3,6) | (5,6) | (6,7) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Transfer | 3 | 14 | 3 | 7 | 3 | 4 | 4 | 2 |

On each occupied square containing **exactly two degree-two sites**, debit two units from each of them and credit two to each of the other two sites. Edge and face transfers each have total zero. The finite local certificate shows that every vertex retains at least six units. Summing gives $14D\ge6m$.

The certificate exhausts the radius-three ball of the three direction coordinates. As shown in the [first local calculation](Face-count-discharging-for-three-shifts.md), every nonzero lattice midpoint step of length at most three has nonzero image under $v\mapsto d(v_1+5v_2+25v_3)$. The rooted degree fixes the occupied first neighbors up to signed permutation. A completed root face has its opposite corner at distance two. Besides the sites tested for neighboring face counts, the program includes all possible neighbors of these opposite corners, so the degrees of **all four** face vertices are known. It retains all possible choices consistent with the lattice progression and full-cube prohibitions. For the four root degrees this takes 1, 13, 66 and 160 completions. They induce 54 different combinations of root type, neighboring types and numbers of degree-two vertices per face. The minimum final balance is exactly six. The enumerator uses integers and the Python standard library. [Complete check](../work/phase24_sharp_face_discharge.py) · [Shared geometric definitions](../work/phase24_face_discharge.py)

Finally let $P$ be the number of deleted cubes. The 13-site substitution gives $13P\le r$ and $m=n-8P$. Thus $7(3n-2\sum C_q)\ge3(n-8r/13)$, which rearranges to the announced formulas. [Lean-checked substitution](RobustSaturatedOverlaps.lean)
