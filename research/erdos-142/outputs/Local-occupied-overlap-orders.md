# How many occupied points identify a denser translate?

**PROVED ON PAPER.** Fix a finite cyclic group, a parent region \(P\), occupied sites \(A\subseteq P\), and a symmetric candidate window \(V\). Use every centre in \(D=\{x:x+V\subseteq P\}\). Write \(n_x=|A\cap(x+V)|\). Drawing a \(k\)-element occupied subset jointly with a containing window weights each centre by \(\binom{n_x}{k}\). Let
\[
 S_k=\sum_{x\in D}\binom{n_x}{k}
    =\sum_{T\in\binom Ak}\left|D\cap\bigcap_{t\in T}(t-V)\right|.
\]
For \(S_k>0\), the mean number of occupied sites under this weighting is exactly
\[
  M_k=k+(k+1)S_{k+1}/S_k.
\]
This follows by counting a further occupied site, and \(M_k>m-1\) certifies a centre with at least \(m\) occupied sites. The successive means are nondecreasing whenever the next is defined: the next distribution weights the previous one by \((n_x-k)/(k+1)\), an increasing function of \(n_x\). All overlaps are taken over permitted centres, including near a parent boundary.

**COMPUTED.** Test the criterion for a density gain of \(3/2\) on the published 137-site progression-free control in \(\mathbb Z/5003\mathbb Z\). The two-frequency shape uses frequencies 63 and 159 and centered residue cutoff 1450. The parent for rows two and three is the translate of that shape centered at 8, with 71 occupied sites out of 1693. Row two adds frequency \(1362=9\cdot63+5\cdot159\) and takes common cutoff 1204. Row three reuses the old frequencies at cutoffs 503 and 1436. All candidate centres, all integer thresholds, and the order-two intersection sum were checked exhaustively.

| Parent and child | Child sites | Permitted centres | Target occupied sites | Maximum | Successful centres | First certifying \(k\) |
|---|---:|---:|---:|---:|---:|---:|
| Whole cycle, two frequencies | 1693 | 5003 | 70 | 74 | 71 | 21 |
| Local parent, three frequencies | 565 | 55 | 36 | 36 | 2 | 20 |
| Local parent, two original frequencies | 579 | 21 | 37 | 36 | 0 | None |

For the second row the success probability rises from \(2/55\) under uniform centres to \(630/8567\) after two-point weighting, and to \(125997795/246055562>1/2\) at order twenty. The certificate with \(k=20\) uses the moments of orders 20 and 21. The third row tests one specified shape. The previous exhaustive search covers the larger family of all pairs of cutoffs reusing these two frequencies. [Nested-window certificates](Nested-frequency-cost-and-radius.md) · [Exact weighted-overlap verifier](../work/phase23_weighted_overlaps.py)

**COMPUTED.** Freeze the 565-site shape and its 55 centres, then draw 256 new uniform 71-site subsets of the same parent and 256 greedy progression-free 71-site subsets. Each paired trial starts with the same seeded shuffle; the greedy rule discards any point that would complete a modular progression. Exactly 10 of 256 sets in each group reach the target of 36. The mean largest occupancy was \(3957/128\) in the uniform controls and \(3913/128\) in the greedy controls. Both ranges were 25–38. The fixed window gave the same hit rate in these two samples. The original cap helped select the window and is therefore reported separately from the controls. [Matched control verifier](../work/phase23_weighted_controls.py)

**IDEA.** This experiment certifies gains for specific shapes. To improve the integer upper bound asymptotically requires proving that a sufficiently cheap shape is available at every local step. In Raghavan's Proposition 4.2, replacing the rank cost \(O(L^4)\) by \(O(L^3)\) with the same gain and radius would give \(\log N=O(L^5\log L)\), where \(L=\log(2/\alpha)\). His integer Theorem 1.4 states \(r_3(N)\le N\exp[-c(\log N/\log\log N)^{1/6}]\), while Theorem 1.5's exponent \(1/5\) applies to finite fields. [Raghavan, Theorems 1.4–1.5 and Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4) · [Bloom and Sisask, integer bound with exponent 1/9](https://arxiv.org/abs/2309.02353)

