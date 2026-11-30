# A sharp small-gap exponent on measurable torus sets

**PROVED ON PAPER.** Let \(S\subseteq\mathbb T^d\) have positive Haar measure, \(d\ge1\), and let \(h:S\to\mathbb R\) be measurable. Take independent uniform \(y,z\in\mathbb T^d\). Count only rows \(y-z,y,y+z\in S\), and write \(g=h(y-z)+h(y+z)-2h(y)\). Their *unconditional* mass at \(g\le u\) satisfies
\[
  F_{S,h}(u)\ \ge\ c_{S,h}\,u^{d/2}\qquad(0<u\le1).
\]
This holds for sets with empty interior and for unbounded finite-valued heights. It places no sign condition on \(g\). In the signed case the event includes negative gaps. When \(g\ge0\) almost everywhere it counts actual near-equalities. The exponent is attained on a small box with the ordinary squared norm. In particular no positive-area planar tile can satisfy \(F(u)=O(u^\beta)\) with \(\beta>1\) for a fixed measurable height.

## Finite certificate

**LEAN-CHECKED.** Write \(I_m=\{0,\ldots,m-1\}\) and let \(A\subseteq I_m\) and \(E\) cover all the middles of occupied rows of positive integer radius whose gap in a real height \(H:A\to[0,B]\) is at most 1. If \(m\ge16\) and \(m^2>32(2B+1)\), then
\[
             |I_m\setminus A|+|E|>m/32.
\]
Indeed remove \(E\) and replace \(H\) by \(\lfloor2H\rfloor\). A surviving proper row now has integer gain at least one. The quadratic span theorem on dense intervals contradicts the assumed height range whenever the combined deletion count is at most \(m/32\). The proof quantifies over every set, real height and covering set. [Lean certificate](DenseIntervalSmallGaps.lean) · [Interval lemma](DenseIntervalSpan.lean) · [Build transcript](../work/phase36_dense_gaps_lean.log)

## The random progression

**PROVED ON PAPER.** First take a positive-measure \(C\subseteq S\) on which \(h\) lies in a fixed interval of length \(W\). Such a \(C\) exists even for unbounded \(h\), by partitioning \(\mathbb R\) into unit intervals. Write \(\alpha=|C|\). Translation continuity of \(1_C\) in \(L^1\) gives \(0<r<1/4\) such that
\[
 |\{x\in C:x+t\notin C\}|\le\alpha/128
 \quad\text{for every }\|t\|_\infty\le r.
\]
This continuity follows by approximation by continuous functions on the compact torus.

Put \(V=[r/2,r]\times[-r,r]^{d-1}\), \(v_0=|V|\). Choose \(x\) uniformly in \(C\) and \(z\) independently uniformly in \(V/m\). Sample \(x+iz\) for \(0\le i<m\). Conditional on \(z\), each site misses \(C\) with probability at most \(1/128\). Take
\[
           m=16+\left\lceil\sqrt{32(2W/u+1)}\,\right\rceil .
\]
Use the finite certificate on the occupied sites, subtracting the lower height endpoint and dividing by \(u\). The number of holes plus the number of low-gap index rows exceeds \(m/32\) on each sampled progression. A middle may belong to several rows, so counting rows only strengthens this estimate. If \(R\) counts such rows, then \(\mathbb E R>3m/128\).

For a positive index radius \(j\) and middle index \(i\), the joint Haar density of the physical middle and step
\((y,w)=(x+iz,jz)\) is at most
\[
 \frac{m^d}{\alpha v_0 j^d}\,1_{\{w\in jV/m\}}.
\]
Indeed the density of \(x\) is at most \(1/\alpha\), and scaling \(z\) by \(j\) in the coordinate chart has Jacobian \(j^d\). All physical steps use the same chart since \(j<m\) and \(r<1/4\). For any given \(w\) with positive first coordinate a compatible \(j\) belongs to \([a,2a]\), where \(a=mw_1/r\). If this interval contains a positive integer, put \(k=\max(1,\lceil a\rceil)\). Then
\[
  \sum_{\substack{1\le j<m\\w\in jV/m}} j^{-d}
       \le \sum_{k\le j\le 2k} 1/k \le 2 .
\]
All other \(w\) give zero. This bound is uniform even in dimension one. There are at most \(m\) middle indices per radius. Summing the density bounds over \(i,j\) gives
\[
 \mathbb E R\ \le\ \frac{2m^{d+1}}{\alpha v_0} F_{C,h}(u),
 \qquad
 F_{S,h}(u)\ \ge\ F_{C,h}(u)\ >\ \frac{3\alpha v_0}{256}\,m^{-d}.
\]
For \(0<u\le1\), \(m\le[17+\sqrt{32(2W+1)}]/\sqrt u\), proving the claim.

**PROVED ON PAPER (sharpness).** Use a coordinate box of side less than \(1/4\) with \(h(x)=\|x\|^2\). Every occupied modular row is an ordinary Euclidean row in that chart, since the integer discrepancy in each coordinate has absolute value less than one. Thus \(g=2\|z\|^2\) for the small representative of the step. Restricting the middle to the concentric half-sized box gives the matching lower estimate, and the step ball gives the upper estimate \(O(u^{d/2})\).

## Consequences for the Erdős 142 construction

**PROVED ON PAPER.** A putative faster exponent on a given positive-measure class of middles also fails. Restrict all three sites to that class and apply the same proof. For a finite list of component heights whose individual gains are nonnegative almost everywhere, apply the theorem to their sum. Its low-gap event implies all components have gap at most \(u\), so their simultaneous near-equalities also have mass at least a constant times \(u^{d/2}\).

The earlier height-window transfer uses the coefficient \(2\sqrt{\log_2(1/\theta)/\beta}\). This theorem shows that varying the regularity of a *fixed* set or its height cannot deliver \(\beta>d/2\). Greater density \(\theta\) at the optimal exponent can still improve the coefficient. For a family changing with scale, the overlap radius \(r\) and bounded-height mass \(\alpha\) appear explicitly above and can tend to zero. The unrestricted integer upper bound in Erdős #142 remains open. [Height-window transfer](Height-window-transfer-from-the-small-gap-distribution.md)

**COMPUTED.** A separate rational checker exhausts all changes of the index multiplicity in the moving step interval at the tested lengths, and counts the low-gain rows on integer intervals with regular and irregular holes. [Checker](../work/phase36_dense_gaps.py) · [Results](../work/phase36_dense_gaps.log)

