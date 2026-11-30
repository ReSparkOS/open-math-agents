# Paying for a frequency with a smaller radius

**COMPUTED.** Inside a fixed 1,693-site neighborhood modulo 5,003, a second density increase by a factor of \(3/2\) is possible on 565 sites by adding the frequency \(1362=9\cdot63+5\cdot159\). Reusing the two original frequency inequalities gives the same gain on at most 555 sites. This ten-site difference matters when the required volume is one third of the parent.

The parent consists of the sites \(x\) satisfying \(\|63(x-8)\|_{5003},\|159(x-8)\|_{5003}\le1450\), where the norm denotes least absolute residue. It contains 71 points of the explicit 137-point cap. The target density is \(213/3386\). For every child below, all inequalities share the indicated center, and every site belongs to the parent. [Cap and first increment](Which-shifts-see-the-original-set.md)

| Child frequencies | Center and integer cutoffs | Occupied / sites | Exact result |
|---|---|---:|---|
| \(63,159\) | 2305; 503, 1436 | 36/579 | Highest density among all 64,666,154 contained parameter triples of size at least 565, below target |
| \(63,159\) | 2305; 510, 1379 | 35/555 | Largest volume reaching target when both radii may shrink independently |
| \(63,159,71\) | 8; 1450, 1450, 837 | 37/565 | Highest density with parent fixed and one additional centered frequency, at size at least 565 |
| \(63,159,1362\) | 166; all 1204 | 36/565 | Regular, common-radius child meeting target |

**COMPUTED.** No third frequency \(63a+159b\) with \(|a|+|b|\le13\) works with a common cutoff at most 1450, any center, and the stated volume and containment. At length 14 only \(\pm(9,5)\) works. These are claims about this cap, parent and gain. The integer cutoffs are distinct from chord radii. A common cutoff \(r\) here corresponds to the chord radius \(2\sin(\pi(r+1/2)/5003)\). For \(r=1204\), under dilation by \(1+v\), \(|v|\le1/300\), the real residue cutoff changes by at most \((2\cdot5003/3)|v|\) by differentiation as in the parent calculation. Starting from a half-integer, at most twice that many integer shells cross. Each shell contributes at most two sites per frequency, giving total variation at most \(8\cdot5003|v|<300\cdot565|v|\). This proves rank-three regularity.

**PROVED ON PAPER.** Let \(B'=B(\Gamma\cup W,\rho)\) be a regular Bohr set of rank \(d'\ge1\) in chord distance. Suppose every \(w\in W\) is a product of signed powers of characters in \(\Gamma\) with sum of absolute exponents at most \(T\ge1\). For \(0<\tau\le1/(100d')\), choose a regular \(D=B(\Gamma,r)\) with \(\tau\rho/(2T)\le r\le\tau\rho/T\). Telescoping on the unit circle gives \(D\subset B'_\tau\). For any set \(A\), some \(z\in B'_{1+\tau}\) satisfies
\[
 \frac{|A\cap(z+D)|}{|D|}\ \ge\ \frac{|A\cap B'|}{|B'_{1+\tau}|}
 \ \ge\ \frac{|A\cap B'|/|B'|}{1+100d'\tau}.
\]
Indeed, each \(x\in A\cap B'\) contributes every center \(x-y\) with \(y\in D\) to the sum over centers. Also \(z+D\subset B'_{1+2\tau}\). A physical parent containing this dilate contains the winning translate. The same statements hold after translating the entire picture. Regularization and this averaging principle appear in [Raghavan, Appendix A, Lemmas A.3 and A.6](https://arxiv.org/html/2603.27045v3#A1).

**PROVED ON PAPER, CONDITIONAL.** Put \(L=\log(2/\alpha)\). Suppose every necessary increment in Raghavan's integer iteration admits his gain \(\sigma_j\ge1+2^{-12}\) and radius guarantee, with a regular child whose spectrum consists of the parent frequencies, \(O(L^3)\) more generators, and words of lengths at most \(T_j\) in this combined list. Assume the original child rank is polynomial in \(L\). Choose \(\tau=\min(1,\log\sigma_j)/(400d')\). The lemma retains gain at least \(\sqrt{\sigma_j}\). Apply it to the set already restricted to its parent. Centered nesting is maintained by retaining the parent generators and bounding the new radius by the parent's. A geometrically nested *translate* needs the additional buffer above.

Gains multiply to at most \(1/\alpha\), so there are \(O(L)\) steps and \(\sum_j\log\sigma_j=O(L)\). Final rank is \(O(L^4)\). The extra log inverse radius per step is at most \(\log T_j+O(\log(2+L))\). Applying the same terminal volume estimate as in the integer proof gives
\[
 \log N=O\!\left(L^4\left[L\log(2+L)+\sum_j\log T_j\right]\right).
\]
Thus \(\sum_j\log T_j=O(L\log(2+L))\) suffices for the proposed upper bound \(r_3(N)\le N\exp[-c(\log N/\log\log N)^{1/5}]\). Polynomial word length suffices, as does \(T_j\le(2+L)^{C\log\sigma_j}\). A uniform bound \(\log T_j=O(L^u)\), \(u>0\), yields the weaker power \(1/(5+u)\) by this estimate. Finding the required generators at every local increment remains open. [Raghavan, Proposition 4.2 and proof of Theorem 1.4](https://arxiv.org/html/2603.27045v3#S4)

**Replay.** Run `python work/phase22_nested_windows.py --referee` with NumPy. It checks every claimed finite threshold. A separate C++17 optimizer reads the space-separated cap list on standard input. [Python referee](../work/phase22_nested_windows.py) · [C++ optimizer](../work/phase22_nested_windows.cpp) · [Transcript](../work/phase22_nested_windows.log)
