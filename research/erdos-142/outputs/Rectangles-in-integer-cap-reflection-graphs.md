# Complete rectangles in rich integer reflection graphs

For integer three-term-progression-free sets \(X,Y\), join \(u\) in one copy of \(X\) to \(v\) in another when \(2u-v\in Y\). Write \(F(X,Y)\) for the number of edges. The two orientations allow common neighborhoods of either centers or endpoints.

**PROVED ON PAPER.** Start with any integer cap \(X_0\subset[0,M)\) of size \(m\), let \(2\le s\le m/2\), and put \(p=s/m\), \(\rho=m/(4M)\). If \(p\rho s\ge64\), there are a translate \(Y_0\) of \(X_0\) and subsets \(X\subset X_0,\ Y\subset Y_0\), both of size \(s\), with

$$\delta:=F(X,Y)/s^2\ge p\rho/4=s/(16M).$$

For every nonempty \(t\)-element set \(U\) in either side and every arithmetic progression window \(P\subset[0,M)\), including the full interval, one has simultaneously

$$|N(U)\cap P|\le 2p^t|X\cap P|+ B_t,\qquad
B_t=t^2\big[(t+4)\log_2(2m)+\log_2(16(M+1)^3)\big].$$

In particular every complete rectangle \(U\times V\) with at least two vertices on each side has

$$ |U||V|\le 4p^2s+O(\log^8(2M)),$$

with an absolute implicit constant.

## Proof

**PROVED ON PAPER.** Summing \(F(X_0,X_0+t)\) over \(-2M<t<2M\) counts \(m^3\) triples. Choose a translate giving at least \(\rho m^2\) edges. Sampling \(s\) of the \(m\) sites for \(X\) retains each edge with probability at least \(s(s-1)/(m(m-1))\). Fix a choice with \(F_0=F(X,Y_0)\ge\rho s^2/2\).

Choose \(Y\) uniformly among the \(s\)-element subsets of \(Y_0\). Write \(w_y\) for the number of pairs giving label \(y=2u-v\). Each \(w_y\le s\). The distinct inclusion indicators have nonpositive covariance, so \(\operatorname{Var} F(X,Y)\le p\sum w_y^2\le psF_0\). Chebyshev bounds the probability of falling below \(pF_0/2\) by \(4s/(pF_0)\le1/8\).

Fix \(U,P\) and one orientation. For a candidate \(v\in X\cap P\), the \(t\) required labels are distinct. Discard candidates requiring a label outside \(Y_0\). Two remaining candidates share a label only when their difference is twice a difference from \(U\), or half a difference in the reverse orientation. Each candidate thus conflicts with at most \(t(t-1)\) others. Greedy coloring gives at most \(t^2\) classes with disjoint required labels within each class.

For a class of size \(b\), let \(Z\) be its number of actual common neighbors. Any \(\ell\) distinct members survive together with probability at most \(p^{t\ell}\), by sampling without replacement. Expanding \(2^Z\) as the product of one plus each survival indicator gives \(\mathbf E2^Z\le(1+p^t)^b\le2^{2p^tb}\). Markov's inequality gives failure probability at most \(2^{-B_t/t^2}\) per class for the asserted threshold \(2p^tb+B_t/t^2\). There are at most \((M+1)^3\) distinct windows, \(m^t\) choices of \(U\), two orientations and \(t^2\) classes. The total failure probability summed over \(t\ge1\) is at most \(\sum_{t\ge1}t^2 2^{-t}/[8(2m)^4]<1/8\). This proves the simultaneous estimates.

Let \(T=\lceil\log_2(2s)\rceil\). If both sides have size at least \(T\), apply the bound to any \(T\) vertices of each side. Since \(sp^T\le1/2\), both side sizes are at most \(1+B_T=O(\log^4(2M))\). If the smaller side has \(2\le t<T\), then \(tp^t\le2p^2\) and the product is at most \(4p^2s+tB_t\). The two cases give the rectangle estimate.

## What the square loss permits

**PROVED ON PAPER.** If \(m/M\ge2^{-(C+o(1))\sqrt{\log_2 M}}\), take \(p=2^{-(\log_2 M)^{1/3}+o(1)}\) by rounding \(s\). The new caps retain leading coefficient \(C\). Every complete rectangle with at least two vertices per side has \(o(s)\) edges even though the reflection graph has at least \(s^3/(16M)\) edges. The union \(4X\cup(4Y+1)\) is an ordinary cap of size \(2s\) in an interval of length \(O(M)\). Its lower rounded midpoint count equals \(F(X,Y)\). [Parity identity and the rich-centers lemma](Independent-caps-and-rounded-midpoint-scales.md)

There is a separate sharpness consequence. Choose initial cap sizes with \(m/M=2^{-(C+o(1))\sqrt{\log_2 M}}\), \(C>0\), taking subsets if needed. For any \(0<\varepsilon<2\) fix \(K>(2-\varepsilon)/\varepsilon\), and take \(p=(1+o(1))\rho^K\). Then \(p^2/\delta^{2-\varepsilon}\le4^{2-\varepsilon}p^\varepsilon/\rho^{2-\varepsilon}\to0\), and \(s\delta^{2-\varepsilon}\) dominates every fixed power of \(\log M\). Consequently the largest two-center neighborhood in either orientation and even the largest complete rectangle with at least two vertices per side have size \(o(\delta^{2-\varepsilon}s)\), counting edges for rectangles. Thus a universal gain of a fixed power beyond the square in the rich-centers lemma is impossible for complete rectangles, even on actual caps of square-root-exponential density. This second thinning changes the leading coefficient by a factor \(K+1\). The construction leaves room for arguments using incomplete rectangles, weights, or additional hypotheses on extremizers.

## Cross edges inside a single reflected label

**PROVED ON PAPER.** A single reflected label forms a matching. Every tournament on \(k\) vertices occurs as the pattern of cross edges among \(k\) edges of one such matching on integer caps of diameter \(O(k^{16})\). In particular every two of those matching edges have exactly one cross edge, and the largest induced submatching inside the specified family has size one.

Start with independent basis vectors \(e_i\). Set \(X=\{e_i,2e_i:1\le i\le k\}\) and \(Y=\{0\}\cup\{2(e_i-e_j):i\to j\}\). The support of a vector shows directly that \(X\) is a cap. All nonzero vectors of \(Y\) are on a common Euclidean sphere and the tournament selects no opposite pair. Strict convexity and the distinct radii of \(z\) and \(2z\) prove that \(Y\) is a cap. On centers \(e_i\) and endpoints \(2e_j\), membership is precisely \(i=j\) or \(i\to j\).

To realize this in the integers send \(e_i\) to \(v_i=i+B i^2+B^2 i^3+B^3 i^4\), \(B=10k^4+1\), and set \(v_0=0\). Equality of four-term sums implies equality of the four power sums by reading base-\(B\) digits. Newton's identities then give equality of the index multisets, repetitions included. Each needed progression test and each cross-edge test becomes such an equality, padding with \(v_0\) when needed. For the \(Y\) tests first divide by two and represent zero by \(v_i-v_i\). The integer realization therefore preserves all stated incidences.

**COMPUTED.** The exact verifier checks the without-replacement moments, cap and reflection identities, and integer tournament realizations. [Python verifier](../work/phase37_upper_rectangles.py) · [Transcript](../work/phase37_upper_rectangles.log)
