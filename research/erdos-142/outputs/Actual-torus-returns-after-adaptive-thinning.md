# Fragmentation needed by progression-free thinning of torus visits

**PROVED ON PAPER.** A gap between attainable distances can make a height window safer than a test based on the shortest torus return predicts. The following bound examines the actual visiting integers. It allows arbitrary offset-dependent deletions, including the best progression-free subset for each offset. If a polylogarithmic fraction of average visits survives, even anisotropic, cross-coupled windows with exponentially many interval pieces per coordinate still incur a log-density loss of order at least \(\sqrt{\log N}\) under the admissible-tile density hypothesis below.

## Counting actual visits at a short return

Let \(U\subset\mathbb T^d\) be measurable, \(\alpha=|U|>0\), and fix a slope \(b\). At Haar-uniform offset \(x\), let \(A_x\) be any measurable choice of a progression-free subset of \(\{0\le n<N:x+nb\in U\}\). One may take the largest such subset using a fixed tie-breaking rule. Put \(D(t)=|(U+t)\setminus U|\). For all positive integers \(j,k\) with \(k\ge3\),

\[
\frac{\mathbb E|A_x|}{N}\le
\frac{r_3(k)}k [\alpha+(k-1)D(jb)]
+\frac{(k-1)j}{N}\alpha. \tag{1}
\]

**Proof.** In each residue modulo \(j\), partition the increasing integers from \([0,N)\) into full blocks of \(k\) and a remainder. Fewer than \(k\) sites remain in each residue. A full block contributes at most \(r_3(k)\) sites, and contributes zero unless the orbit visits \(U\) at least once there. The union of the \(k\) possible hitting events has measure at most \(\alpha+(k-1)D(jb)\). Starting with the first event, each successive event adds at most its difference from the immediately preceding event. All these differences have measure \(D(jb)\). The expected number of retained sites among all remainders is at most \((k-1)j\alpha\). Summing gives (1). This proof uses progression-freeness of the output integers and imposes no conditions on which torus chords the input window realizes.

## Anisotropic return and total cost across scales

Suppose that the one-sided translation losses satisfy
\[
 D(z e_i)\le V_i\|z\|_{\mathbb T}\quad (1\le i\le d).
\]
For instance, \(V_i\) can be the integral of the number of interval components in the torus sections parallel to axis \(i\). Translating an interval by \(z\) adds at most \(\|z\|_{\mathbb T}\) of its length. An entire circle section can be assigned zero cost. The triangle inequality for one-sided loss (half of symmetric-difference mass), together with translation invariance, gives \(D(t)\le\sum_i V_i\|t_i\|_{\mathbb T}\).

Assume \(\mathbb E|A_x|\ge\kappa\alpha N\), where \(0<\kappa\le1\). Choose \(k\ge3\) with \(r_3(k)/k\le\kappa/4\), put \(P=\lfloor\kappa N/(4k)\rfloor\), and let \(M_i=\max(1,\lceil (k-1)dV_i/\alpha\rceil)\). Then
\[
 \prod_i M_i>P. \tag{2}
\]
Indeed, otherwise two of \(0,b,\ldots,Pb\) share a box in the corresponding rectangular grid. Their difference \(jb\) has lifts of absolute coordinate value at most \(1/M_i\), whence \((k-1)D(jb)\le\alpha\). Formula (1) gives at most \(3\kappa\alpha/4\), a contradiction. This also applies to a randomly selected slope independent of the offset if the required fraction holds on average, by applying (1) to the best output at each slope and the same return construction whenever the product is at most \(P\).

For \(V\ge0\) write \(\log^+V=\log\max(1,V)\), and set \(s=\log(1/\alpha)\). When \(\kappa N\ge8k\), taking logarithms of (2) gives
\[
\log N-\log(8k/\kappa)
<ds + d\log(1+(k-1)d)+\sum_i\log^+V_i. \tag{3}
\]
Strictness follows from \(M_i\le1+(k-1)dV_i/\alpha\) and \(P\ge\kappa N/(8k)\). The product theorem applies to any measurable input window with finite \(V_i\).

## Implications for a torus height construction

Suppose \(U\) is contained in a measurable torus tile carrying a real height with weak midpoint gain everywhere and strict gain for distinct endpoints. Then \(\alpha\le\rho^d\) with \(\rho=0.841435\), by the finite-field transfer. Write \(\lambda=-\log\rho\), so \(d\le s/\lambda\). [Tile-density proof and rational constant](Finite-group-transfer-and-density-limit.md) · [Ellenberg–Gijswijt's polynomial bound](https://arxiv.org/abs/1605.09223)

Let \(N\to\infty\). For fixed \(\kappa>0\) the required \(k\) exists by Roth's theorem. More generally, if \(\kappa\ge(\log N)^{-C}\) for some fixed \(C\), the published bound \(r_3(k)/k\le\exp[-c(\log k)^{1/12}]\) permits a choice with \(\log k=O_C((1+\log\log N)^{12})=o(\sqrt{\log N})\). [Bloom and Sisask, Theorem 1](https://arxiv.org/html/2302.07211v3)

* If \(\sum_i\log^+V_i\le A d^2\) for a fixed \(A\ge0\), then
  \[
  s\ \ge\ \left(\frac{\lambda}{\sqrt{\lambda+A}}-o(1)\right)\sqrt{\log N}.
  \]
  To see this, restrict attention to a subsequence with \(s=O(\sqrt{\log N})\), since any larger loss meets the bound. The middle term on the right of (3) is \(o(\log N)\), and \(ds+Ad^2\le s^2(\lambda+A)/\lambda^2\). Since output density is at most \(\alpha\), the same lower bound on log-density loss holds for the retained sets on average.
* Conversely, average density \(\exp[-o(\sqrt{\log N})]\) at such retention forces
  \[
  \sum_i\log^+ V_i\ \ge\ (1-o(1))\log N.
  \]
  The conclusion holds in every unimodular integer coordinate system. Thus winding a simple window around the torus through a large integer shear does not avoid the obstruction. More generally, if \(U=F^{-1}(W)\) for a surjective torus homomorphism, the visit mask for \((U,b,x)\) agrees exactly with that for \((W,Fb,Fx)\). The image offset is Haar. Extra apparent fragmentation introduced by a high-frequency covering map cannot by itself improve the distribution of even the best retained size.

**Application to discontinuous heights.** Suppose the window is described using an arbitrary Boolean combination of \(J\) polynomial inequalities of degree at most \(D\) in ordinary representatives on the unit cube. On a line each nonzero univariate polynomial has at most \(D\) real zeros. Identically zero restrictions are constant tests. Hence almost every sectional indicator changes only at those zeros and at the coordinate seam. One may take \(V_i\le1+JD\), independent of the coefficients, the separation between thresholds and cross terms. This includes arbitrary piecewise companding formulas when their physical domains and window tests admit such a joint description. Even \(JD=\exp[O(d)]\) falls under the first consequence. This rules out changing the power through this class of windows. The leading coefficient in an individual construction can still improve.

## The unrestricted one-dimensional window recovers the original problem

**PROVED ON PAPER.** The leading fragmentation requirement is sharp as a reduction. For an arbitrary integer cap \(C\subseteq[0,N)\), take the fixed admissible semicircle \([0,1/2)\) with height \(2x^2\), slope \(b=1/(2N)\), and, for \(0<c\le1\), select
\[
U_c=\bigcup_{a\in C}\left[\frac{a}{2N},\frac{a+c}{2N}\right).
\]
This is a union of intervals in that single increasing height. Write the offset as \((h+z)/(2N)\) with integer \(h\) and \(0\le z<1\). For \(z\ge c\) there are no visits. Otherwise the visiting indices are the integers \(n\in[0,N)\) such that \(h+n\bmod 2N\in C\). If three such indices formed an increasing progression, their distinct endpoints remain distinct modulo \(2N\). The three corresponding elements \(a,b',c'\in C\) satisfy \(a+c'-2b'\equiv0\pmod{2N}\), and their representatives force \(|a+c'-2b'|\le2N-2\), hence equality over the integers. This contradicts the choice of \(C\). Every offset therefore has a progression-free mask before any thinning.

The half-cell choice \(c=1/2\) is the pixel witness in the earlier random-slope calculation. Choosing the matched slope here gives progression-freeness at every offset and also permits full cells. [Earlier pixel witness](Progression-mass-and-random-deletion.md)

For \(c<1\) the arcs have positive gaps, so the best one-sided variation constant is precisely \(V_1=|C|\). The upper bound follows by summing the arc losses, and equality holds at every sufficiently small positive translation. If a hypothetical improvement gave \(|C|=N\exp[-o(\sqrt{\log N})]\), then \(\log V_1=(1-o(1))\log N\), meeting the leading necessary cost. With \(c=1\) the density is exactly \(|C|/(2N)\). Taking \(C\) optimal gives the two-sided comparison
\[
\frac{r_3(N)}{2N}\le\sup |U|\le\frac{r_3(N)}N,
\]
where the supremum allows finite unions of height intervals on that fixed semicircle and any slope for which all length-\(N\) visit masks are progression-free. The upper bound just averages their sizes. Allowing arbitrarily fragmented windows in dimension one thus already gives the growth problem for \(r_3(N)\) up to a factor of two.

**Scope.** The conclusion counts the contribution obtained by averaging offsets. It allows selective removal by actual step, by distance spectrum, by other blocks, or by global optimization on the complete visit mask. It leaves open windows with larger intrinsic translation variation, retention much smaller than the stated range, and exceptional offsets that succeed despite a small average. No upper bound for unrestricted \(r_3(N)\) follows. [Earlier global distance-separation argument](Short-torus-returns-and-heavy-height-slabs.md)

**COMPUTED.** The companion exhausts all nonempty supports and slopes on \((\mathbb Z/3)^2\) and \(\mathbb Z/7\), and checks three cross-coupled supports on \(\mathbb Z/5\times\mathbb Z/7\). For each visit mask in the ordinary interval \([0,11)\) it finds the optimal surviving cap by exact branching. It checks 67,116 block inequalities, verifies the anisotropic translation bound directly, and checks all 43,396 offset/phase cases of the half-cell encoding for integer caps up through 11. [Checker](../work/phase31_scale_pruning.py) · [Transcript](../work/phase31_scale_pruning.log)

