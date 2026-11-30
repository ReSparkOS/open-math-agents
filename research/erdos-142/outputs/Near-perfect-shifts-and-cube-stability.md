# What near-perfect differences force in an integer cap

**PROVED ON PAPER.** Let \(A\) be a finite nonempty subset of the integers with no nonconstant three-term arithmetic progression. Choose \(k\ge1\) distinct positive differences \(d_1,\dots,d_k\). Write \(n=|A|\), \(C_i=|A\cap(A+d_i)|\), \(\delta_i=1-2C_i/n\), and \(D=\sum_i\delta_i\). Assume the binary subset sums of the \(d_i\) are distinct. Pairwise distinct 2-adic valuations suffice. Let \(Q\) be the set of the \(2^k\) binary subset sums.

Some integer translate of \(Q\) has at least \((1-kD/2)2^k\) points in \(A\). The assertion also applies to any subcollection, using its own size and its own sum of deficiencies.

### Transport of a binary address

For each \(i\), join two elements of \(A\) when their difference in absolute value is \(d_i\). These edges form a matching since a vertex with two neighbors would be the middle of a progression. Swapping the matched partners and fixing the other vertices defines a permutation \(T_i\) of \(A\). At \(x\) write \(s_i(x)\) for the sign of \(T_i x-x\), choosing \(+1\) if \(T_i x=x\).

For distinct \(i,j\), the components of the two matchings together are four-cycles or paths with at most four vertices. Indeed, if a simple alternating segment has three edges and its first and third steps have opposite signs, its endpoints differ by the middle step, so the segment closes to a four-cycle. Otherwise any simple segment with four edges would take its two steps of each color in the same direction. Its first, third and fifth vertices would form a nonconstant progression. Components are finite and have degree at most two. A path has exactly two missing color incidences, including the isolated-vertex case. Thus the fraction of vertices outside four-cycles is at most \(2(\delta_i+\delta_j)\). On a four-cycle a \(j\)-move preserves the sign of the \(i\)-move. To see this, the two opposite steps of each color must have opposite signs along the traversal because the positive differences are distinct.

Choose \(x\) uniformly in \(A\), and independently include each index in \(S\) with probability \(1/2\). Apply \(T_j\) in increasing order of the included indices. Require every chosen \(i\) to be matched at \(x\). Its total failure probability is at most \(D/2\). For each chosen \(j<i\), also require the vertex just before applying \(T_j\) to be on an \(i,j\) four-cycle. Conditional on \(S\), each fixed prefix of the permutation word sends uniform \(x\) to a uniform point. The expected sum of the pair failure probabilities is at most
\[
\frac14\sum_{j<i}2(\delta_i+\delta_j)=\frac{k-1}{2}D .
\]
When all requirements hold, each chosen direction still has its original sign when applied. The endpoint in \(A\) is exactly \(x+\sum_{i\in S}s_i(x)d_i\). For some anchor \(x\), at least the indicated fraction of its addresses succeed. Changing signs only translates the full cube, and distinct addresses give distinct points.

### Robust diameter bound by ternary packing

**PROVED ON PAPER.** Suppose any translate of a proper binary cube \(Q\) has all but a fraction \(\varepsilon\) of its points in an integer cap. If two distinct ternary vectors in \(\{0,1,2\}^k\) have the same weighted sum and differ on \(t\) coordinates, then \(\varepsilon\ge 2^{-t}\).

Indeed, subtract the two vectors to obtain coefficients in \(\{-2,-1,0,1,2\}\). In each of the \(t\) nonzero coordinates write that coefficient as \(b_0+b_2-2b_1\) with bits \(b_0,b_1,b_2\). These coordinate triples form three addresses satisfying the progression equation on the indicated face. They cannot all coincide since at least one coefficient is nonzero and binary addresses are injective. If two of their integer images coincide then the progression equation makes the third equal too. Thus their images give a nonconstant progression. Copy the three addresses across all \(2^{k-t}\) choices of the remaining bits. The resulting progressions are vertex-disjoint by binary injectivity, so \(A\) misses at least \(2^{k-t}\) points.

For any integer \(0\le u\le k\) with \(\varepsilon<2^{-2u}\), the fibers of the ternary weighted-sum map are codes of Hamming distance greater than \(2u\). Disjoint ternary balls of radius \(u\) within each fiber's packing of the ambient cube give
\[
  1+2\sum_i d_i \ \ge\ \sum_{j=0}^u {k\choose j}2^j .
\]
In detail, each fiber has at most \(3^k/\sum_{j\le u}{k\choose j}2^j\) elements, and all image values lie between zero and \(2\sum_i d_i\). If \(\varepsilon<2^{-k}\), all \(3^k\) image values are distinct. The preceding transport theorem permits \(\varepsilon=kD/2\) whenever it gives a nontrivial guarantee. The diameter in this assertion is that of \(Q\). To infer a diameter bound on \(A\), one can apply the transport theorem to each subcollection whose guaranteed missing count is below one, which puts a complete translate of that subcube inside \(A\).

### One deletion can destroy ternary injectivity

**PROVED ON PAPER.** For every \(k\ge2\) take \(d_i=4^{i-1}\) for \(1\le i<k\), put \(s=\sum_{i<k}d_i\), and take \(d_k=2s\). The valuations are distinct. There is exactly one nonzero ternary collision relation up to sign as a coefficient vector, namely \(2\sum_{i<k}d_i-d_k=0\). For a relation with coefficients bounded by two, a nonzero last coefficient has to be \(\pm1\), and equality in the triangle inequality dictates all other coefficients. If the last coefficient vanishes, the largest earlier nonzero digit dominates all lower terms.

The only nonconstant progressions of the full binary cube are \((0,s,2s)\) and \((s,2s,3s)\). In fact a coefficient \(+2\) forces endpoint bits \(1,1\) and middle bit \(0\); the coefficient \(-1\) then forces middle bit \(1\) and opposite endpoint bits. Reversing all signs gives the second progression. Deleting the point \(s\) therefore leaves a cap of size \(2^k-1\). For each direction the original coordinate pairs still match all but one of its surviving vertices, hence \(\delta_i=1/(2^k-1)\). Its ternary collision changes all \(k\) coordinates. Thus the missing fraction \(2^{-k}\) in the face bound is sharp, and even exponentially small shift deficiencies can coexist with a ternary relation. This example does not determine the best coefficient in the transport theorem.

For complete cubes, ternary injectivity for a progression-free proper binary cube appears explicitly in Proposition 4.1 of [Korsky, *Arithmetic Progression-Free Hilbert Cubes and Bandwidth*](https://arxiv.org/html/2606.24139v1#S4). The finite verifier for the stability statements is [phase22_near_perfect_cubes.py](../work/phase22_near_perfect_cubes.py).
