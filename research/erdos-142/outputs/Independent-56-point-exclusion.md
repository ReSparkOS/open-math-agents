# Independent reproduction of the 56-point exclusion

**COMPUTED.** The finite computation for the planar upper bound \(163/441\) now has a second enumeration for the previously shared input and for the short-first-layer branch. Starting from source, the [reproduction script](../work/phase25_referee_163.sh) regenerates the 89 verified types of 19-point subsets of \((\mathbb Z/7)^2\) and the 50 opposite pairs, then performs all three 56-point searches. The [complete output](../work/phase25_full_referee.log) includes both intermediate counts and the final nine-layer calculation. The bound itself and the reduction to these finite groups are given in [the planar area proof](Planar-area-163-over-441.md).

| First and second removal | Candidates including multiplicity | Admissible |
|---|---:|---:|
| First in the 18-point layer | 794,723 | 0 |
| First in a 19-point layer, second in the other 19-point layer | 9,335,721 | 0 |
| First in a 19-point layer, second in the 18-point layer | 3,492,046 | 0 |

**PROVED ON PAPER.** A nonempty peelable set of size at least two has a first removable site \(p\) and a second removable site \(q\) after \(p\) is deleted. Conversely, once both removals are legal, testing the remainder suffices. For a fixed allowed domain, fix \(p,q\), remove both from the pool and forbid \(2p-q\). Two remaining sites are incompatible if they are reflections of each other about \(p\) or \(q\). Every valid remainder is therefore an independent set of the resulting finite graph. A matching of \(k\) disjoint edges forces at least \(k\) sites to be omitted. This bound only prunes impossible branches. Include/exclude recursion at a vertex divides all possibilities into disjoint cases. Directly testing exposure and peeling decides the resulting subsets.

**COMPUTED.** The [new partner generator](../work/phase25_partner_referee.cpp) enumerates the 18-point subsets of each of the 89 complementary domains this way. It regenerates 84,268 distinct ordered pairs and verifies that the origin is the unique hole in each. The program accepts only the previously verified 19-point representatives. The sorted output agrees line-for-line with the original search, including the actual masks and exposed sites. Its normalized SHA-256 is `a18266223e37eedb48c2821b454c4e6a09d4ee8069d638d7282000b7300342d3`. Feeding this newly generated file into the [second join implementation](../work/phase8_mixed56_join.cpp) reproduces both long-layer rows of the table.

**COMPUTED.** The [new short-first-layer checker](../work/phase25_short_referee.cpp) takes the independently checked 50 opposite pairs. It covers 3,136 second-removal choices, which lead to 2,450 distinct short-layer domains. For each candidate it tests peeling using reflected endpoints and single-site removals. The recorded count of 794,723 includes the multiplicity induced by the second-removal choice.

**LEAN-CHECKED.** Given the two finite capacities (19 on the seven-by-seven plane, 55 on three layers), the [formal bridge](PlanarLayerDeficit.lean) proves the (163/441) Haar-area bound for an arbitrary measurable planar subset carrying a strict real midpoint height. Lean checks the nine layer counts, the actual grid homomorphism and averaging over translations. [Pinned build and axiom reports](../work/phase25_planar_layer_lean.log)

**Scope.** These are separate implementations of the finite cases in a computer-assisted proof. They share the mathematical reduction and the independently validated seven-by-seven catalogue. The exhaustive finite searches are implemented in C++. From the research directory run `bash work/phase25_referee_163.sh` with a C++17 compiler supporting OpenMP, Python 3 and standard GNU utilities.

