# A horizontal section bound for the remaining zero sheet

**PROVED ON PAPER and COMPUTED.** For the flat tile at positive trim \(\epsilon=10^{-9}\), fix the old polygons and both odd sheets. Allow every height to change and every point on the zero sheet to move anywhere in the prescribed base strip. The total physical area stays below **0.299905333305**. If every point of the original curved zero sheet must also survive, the area stays below **0.298594422365**. The first inequality allows both adding and deleting original zero points throughout the strip. [Exact program](../work/phase30_horizontal_capacity.py) · [Underlying height-independent exclusions](Flat-wall-unrestricted-cover.md)

**PROVED ON PAPER.** At almost every physical ordinate the occupied set is measurable. On that horizontal circle the real height still has a strict midpoint inequality for distinct endpoints. Its length is at most one half. One short proof takes a translated grid of odd size \(m\), chooses an occupied site of greatest height on it, and reflects the occupied sites through this point. The two sets overlap only at the center, since any noncentral overlap would give the center a pair of distinct occupied endpoints. The occupation count is at most \((m+1)/2\). Integrating over translations and sending odd \(m\) to infinity gives the section bound. Fubini then gives at most \(1/(2b)\) in any horizontal band of height \(1/b\).

**PROVED ON PAPER.** Let \(R\) consist of the old polygons, both odd sheets and the potential zero footprint after excluding the two earlier regions and the certified rectangles. For \(b=2s\), with \(s\) the grid certificate's subdivision count, write \(R_k\) for the area of \(R\) in band \(k\). Every admissible candidate in this family is contained in \(R\) up to null sets. Thus the upper bound is \(\sum_{k=0}^{b-1}\min(R_k,1/(2b))\). Both inputs are necessary: where the geometrical budget is small the area of the footprint is limiting, and where the footprint is wide the one-dimensional theorem is limiting.

**COMPUTED.** The verifier clips the raw polygons in rational arithmetic. Each excluded rectangle of side \(1/s\) in the \((a,n)\) plane has physical ordinate \(y=5/24+(a+n)/2\), so it occupies exactly half of its area in each of two consecutive bands. The code restores overlaps of each rectangle with the period-three/five exclusions by clipping its two triangles separately. As a check, the sum before imposing horizontal capacity has to reproduce exactly the earlier rational ceiling in each case.

| Points that must stay | Number of bands | Bands exceeding the cap | Exact upper area |
|---|---:|---:|---:|
| Old polygons and two odd sheets | 384 | 101 | \(24232950741686984253797/80802000000000000000000\) |
| Entire original flat tile | 768 | 104 | \(16084684343906963968231/53868000000000000000000\) |

Run the independent rectangle referee first, then the following commands from the directory containing the sibling research folders. Both use only the Python standard library.

    python work/phase30_horizontal_capacity.py work/phase29_cover192.json
    python work/phase30_horizontal_capacity.py work/phase29_full384.json

[Circle theorem](CircleHeightOptimum.lean) · [Rational transcripts](../work/phase30_horizontal_capacity.log)

