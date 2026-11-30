# Uniform rectangles in rounded-midpoint graphs of integer caps

**PROVED ON PAPER.** For an ordinary progression-free integer set \(A\), take its even elements as the left side \(E\) of a bipartite graph and its odd elements as the right side \(O\). Join \(a,b\) exactly when \(\lfloor(a+b)/2\rfloor\in A\). Its number of edges is the rounded-midpoint count \(W(A)\). For nonempty sides write \(\delta=W(A)/(|E||O|)\).

Say the graph has the following property for \(t>0\). Whenever \(U\subseteq E,\ V\subseteq O\) satisfy \(|U|\ge\delta^t|E|\) and \(|V|\ge\delta^t|O|\), their edge density lies in

$$[\delta(1-\delta^t),\ \delta(1+\delta^t)].\tag{1}$$

For every sufficiently large prime \(p\), put \(\alpha=r_3(p)/p\). There exists an ordinary cap \(A\) of size \(\asymp\alpha p\) in \([0,64p)\) with both sides of size \(\asymp |A|\), with \(\delta=(1+o(1))\alpha^{12}\), satisfying (1) at \(t=1/25\). The subsets in (1) are arbitrary and may depend on the entire graph.

Fix \(0<a<1\). The ordinary bound \(r_3(N)/N\le\exp[-c(\log N)^a]\) is therefore equivalent, allowing different positive constants, to the rounded-count bound \(W(A)\le |A|^2\exp[-c'(\log |A|)^a]\) on just those integer caps having (1) at \(t=1/25\). One implication is the existing rounded-midpoint equivalence. For the other, the constructed graph has \(W(A)\gg\alpha^{12}|A|^2\) and \(\log |A|=(1+o(1))\log p\). This proves the desired saving for prime lengths. For general \(N\) use a prime \(N<p<2N\). [Rounded-midpoint equivalence](Rounded-midpoints-and-the-original-progression-count.md)

## A cyclic cap with prescribed density

**PROVED ON PAPER.** Let \(L=\log(1/\alpha)\). Known bounds on \(r_3\) give \(\log\log p=o(L)\) and \(L=O(\sqrt{\log p})\). Apply the earlier cyclic Fourier construction at the odd integer \(M\) closest to \(\exp(16L)\). It gives a cyclic cap \(Y_0\) of density \(\beta_0\gg\alpha^{35/3}\) and nonzero normalized Fourier coefficients bounded by \(C\alpha^2\). Here a normalized coefficient is \( |Y_0|^{-1}\sum_{y\in Y_0}\exp(2\pi i\gamma y/p)\). [Cyclic construction, equation (1) and first Fourier estimate](Near-extremal-caps-with-uniform-Bohr-densities.md) · [Raghavan, integer upper bound](https://arxiv.org/abs/2603.27045) · [Elsholtz–Hunter–Proske–Sauermann, integer lower bound](https://arxiv.org/abs/2406.12290)

Put \(b=\alpha^{12}\), which satisfies \(b<\beta_0\) for large \(p\). Thin the members of \(Y_0\) independently with retention \(b/\beta_0\). For each of the \(p\) character sums, its real and imaginary parts deviate from their expectations by at most \(p b\alpha^2\) simultaneously with positive probability. Indeed the bounded independent summands have individual ranges of length at most one, so the total failure probability is at most \(4p\exp[-2p b^2\alpha^4]=o(1)\). Include the trivial character. This gives a cyclic cap \(Y\) with density \(\beta=b(1+O(\alpha^2))\) and nonzero normalized Fourier coefficients \(O(\alpha^2)\).

For arbitrary \(U_0,V_0\subseteq\mathbb Z/p\), Fourier inversion and Cauchy–Schwarz now give

$$\left|\sum_{u\in U_0,v\in V_0}1_Y(u+v)-\beta|U_0||V_0|\right|
\le C\beta\alpha^2 p\sqrt{|U_0||V_0|}.\tag{2}$$

In fact the unnormalized nontrivial Fourier coefficients of \(1_Y\) have size at most \(C p\beta\alpha^2\), and the sums of squared unnormalized Fourier coefficients of the indicator functions of \(U_0,V_0\) are \(p|U_0|,p|V_0|\).

## Encoding the full endpoint graph

**PROVED ON PAPER.** Partition a largest ordinary cap in \([0,p)\) into at most four intervals of length at most \(\lfloor p/3\rfloor\), and translate its largest part to obtain \(X\subset[0,p/3)\) of size \(m\ge\alpha p/4\). Read \(Y\) in \([0,p)\), take \(q=32\), and form

$$A=2qX\ \cup\ (qY+3)\ \cup\ (2qX+7).$$

Reduction of a midpoint equation modulo \(q\) forces all three tags equal. Their integer residual has magnitude at most \(14\), and \(\{0,3,7\}\) contains no proper progression. Each of the three pieces separately is an ordinary cap, so \(A\) is an ordinary cap.

The even endpoint \(2qx\) and the odd endpoint \(2qz+7\) have rounded midpoint \(q(x+z)+3\). Since \(0\le x+z<p\), this belongs to \(A\) exactly when \(x+z\in Y\) modulo \(p\). Every additional odd endpoint \(qy+3\) is isolated. Its rounded midpoint with \(2qx\) is \(qx+qy/2+1\), congruent to \(1\) or \(17\) modulo \(32\). Thus the *entire* graph is described by (2) on its two \(X\) sides together with \(p\beta\) isolated odd endpoints. Their number divided by \(m\) is \(O(\alpha^{11})\).

Taking both sides in full in (2) gives \(\delta=\beta(1+O(\alpha))\), since \(p/m=O(1/\alpha)\). For subsets of the sizes required in (1), remove the isolated columns from \(V\), obtaining \(V_0\). Their removed proportion is \(O(\alpha^{11}\delta^{-t})\). When \(U\) is read in \(X\), (2) divided by \(\beta |U||V|\) bounds the discrepancy from the expected density by

$$O\!\left(\alpha^{11}\delta^{-t}+\alpha\delta^{-t}\right).$$

For \(t=1/25\), \(\delta\sim\alpha^{12}\), so this is \(O(\alpha^{13/25})=o(\delta^{1/25})\). Replacing \(\beta\) by \(\delta\) in the comparison costs a further relative \(O(\alpha)\). This proves (1), including its coefficient one.

**PROVED ON PAPER.** The threshold can be increased to any fixed \(t<3/32\) at the expense of the exponent 12 in the relationship with \(\alpha\). Use \(\log M\sim KL\), with \(M\) the odd integer nearest \(\exp(KL)\), and thin to density \(\beta\sim\alpha^B\), choosing \(B>1+2K/3\) and \(K/8>1+2Bt\). For large \(K\) these conditions are compatible exactly when \(t<3/32\). Choose \(K,B\) also large enough that \(B-1>2Bt\). Use Fourier tolerance \(\alpha^{K/8}\) in the thinning step. Then the relative error in (1) is bounded by \(O((\alpha^{B-1}+\alpha^{K/8-1})\delta^{-t})=o(\delta^t)\). This threshold describes the stated estimates.

The reduction leaves available tests that couple the two endpoint choices or track their shared midpoint labels. The integer cap itself keeps the leading density coefficient of the input extremal cap, since its size and ambient length change by bounded factors. The edge density is asymptotic to \(\alpha^{12}\) in the first construction. The equivalence for rounded counts preserves the power of \(\log N\) and allows a change of coefficient.

**COMPUTED.** An exact finite verifier builds the graph from integer endpoints and checks every rectangle against the centered form of (2) in a cyclic difference-set example. [Exact checker](../work/phase40_dual_rounded_rectangles.py) · [Transcript](../work/phase40_dual_rounded_rectangles.log)
