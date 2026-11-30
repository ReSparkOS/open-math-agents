# Losing a dimension when a tile height is constant on parts of its fibres

**PROVED ON PAPER.** Split the torus as \(\mathbb T^{q}\times\mathbb T^{k}\) with \(q,k\ge1\). Let \(h:S\to\mathbb R\) be any finite-valued measurable height on a measurable set. Suppose there are a positive-measure set \(P\subset S\) and a measurable \(H:\mathbb T^{q}\to\mathbb R\) such that \(h(b,t)=H(b)\) almost everywhere on \(P\). Then the unconditional mass of occupied rows of gap at most \(u\) satisfies
\[
                   F_{S,h}(u)\ \ge\ c\,u^{q/2}\qquad(0<u\le1).
\]
The transverse sections of \(P\) can be different and can all have empty interior. The exponent counts only the dimensions of the base. The result holds for signed gaps. A torus automorphism gives the corresponding statement for any fixed connected subtorus with a complementary torus.

**Consequence for Erdős #142.** On every planar measurable tile with weak midpoint Jensen almost everywhere, overfilling half of a positive-measure family of parallel primitive circles forces \(F(u)\gtrsim\sqrt u\). This rules out the optimal exponent \(1\) for such a planar tile, regardless of how its height is chosen. In particular, the prior saturation obstruction on the two old odd sheets survives arbitrary measurable, possibly empty-interior extensions. [Earlier open-tile argument and the relevant ridge levels](Diagonal-saturation-and-transverse-small-gaps.md)

## Transfer through the fibres

**PROVED ON PAPER.** Write \(P_b=\{t:(b,t)\in P\}\), discarding exceptional null sets so the height identity holds on the chosen fibres. For three fibre sets put
\[
 \Lambda(B_-,B_0,B_+)=\int 1_{B_-}(y-z)\,1_{B_0}(y)\,1_{B_+}(y+z)\,dy\,dz .
\]
Changing one set changes this integral by at most its symmetric-difference measure, since each site has uniform Haar law. Every positive-measure \(B\) has \(\Lambda(B,B,B)>0\), by translation continuity at the zero step.

The space of measurable fibre sets modulo null sets, with distance given by symmetric-difference measure, has a countable dense family \(B_j\) (for example finite unions of rational rectangles). Every positive-measure fibre \(P_b\) lies within \(\Lambda(B_j,B_j,B_j)/6\) of some such \(B_j\): approximate \(P_b\) arbitrarily well and use the three-term continuity estimate for \(\Lambda\). The distance to each \(B_j\) is a measurable function of \(b\). Hence one choice \(B\) works throughout a measurable base set \(U\) of positive measure. Write \(L=\Lambda(B,B,B)>0\). For any \(b_-,b_0,b_+\in U\) the mass of compatible fibre rows is at least \(L/2\). The height gap on these rows equals the base height gap. Fubini gives
\[
                   F_{S,h}(u)\ \ge\ (L/2)F_{U,H}(u)
                       \ \ge\ c\,u^{q/2},
\]
by the [small-gap theorem for arbitrary measurable sets](Small-gaps-on-arbitrary-measurable-tiles.md). Choosing measurable representatives changes none of the joint laws.

**PROVED ON PAPER.** In particular, a fixed tile with \(F(u)=O(u^\beta)\), \(\beta>q/2\), must have atomless height distributions on almost every occupied \(k\)-dimensional fibre. If the restricted Haar distribution of \(h\) had an atom on a positive-measure set of fibres, normalize each nonempty fibre to a probability space. Each atom contains a rational probability strictly between its left and right cumulative probabilities. Some fixed rational \(p\) works on a positive-measure set of fibres, since there are only countably many \(p\). The \(p\)-quantile \(H_p(b)\) is measurable by taking the infimum over rational height thresholds. Then \(P=\{(b,t)\in S:h(b,t)=H_p(b)\}\) has positive measure, contradicting the displayed bound. Empty fibres can be assigned any quantile.

## Half-fibre and reflection tests under measurable weak Jensen

**PROVED ON PAPER.** Suppose the height satisfies \(g\ge0\) for almost every occupied ambient row. The same weak inequality holds for almost every internal row in almost every fibre of any fixed subtorus. To justify restriction to these Haar-null directions, extend \(h\) by zero off the tile. For a fixed step \(z\), integrate over \(y\) the negative part of \(g(y,z)\) truncated at one, times the three site indicators. This function of \(z\) is continuous: translations of each finite measurable height converge in measure, and the bounded integrands then converge in \(L^1\). The integral vanishes for almost all ambient steps, hence for every step. Now integrate over the subtorus of internal steps and use Fubini.

Fix a good fibre on which the height distribution is atomless. Every positive-measure subset \(A\) of this fibre admits a reflection with zero overlap:
\[
                  \min_{v\in\mathbb T^k}|A\cap(v-A)|=0.
\]
First restrict \(A\) to a bounded height range. Its essential supremum \(M\) is finite. Choose typical middles \(y_j\in A\) with height above \(M-1/j\). For almost every reflected pair in \(A\) about \(y_j\), both endpoint heights exceed \(M-2/j\), by weak Jensen and the upper bound \(M\). Thus the overlap at \(2y_j\) tends to zero, since the height law has no atom at \(M\). Compactness and continuity of the overlap in the shift give the minimum. For unbounded heights, truncate at increasing bounds. The overlaps for the truncations converge uniformly to those for \(A\), since the change is at most twice the removed mass.

In particular \(|A|\le1/2\). More locally, if \(A\subset D\) for any measurable footprint in that fibre, then
\[
                 |D\setminus A|\ \ge\ \tfrac12\min_v |D\cap(v-D)|.
\]
This applies to every measurable subset on almost every fibre at any exponent \(\beta>q/2\).

For the direct quantitative claim in the introduction, if a positive-measure set of fibres has occupancy above \(1/2\), truncate to a common bounded range preserving that property on a positive-measure subfamily. On each such fibre with occupied mass \(\sigma>1/2\), the same near-supremum argument forces an atom of mass at least \(2\sigma-1\) at the essential supremum, since every reflection has overlap at least \(2\sigma-1\). The fibre transfer gives \(F(u)\gtrsim u^{q/2}\). More generally, it suffices that a positive-measure family of fibres of a measurable subset has positive minimum reflection overlap. None of these results gives an upper bound for unrestricted sets of integers.

**COMPUTED.** The finite product checker independently compares the full row enumeration with the lower bound from the common fibre model, including irregular fibres. [Checker](../work/phase36_fibre.py) · [Transcript](../work/phase36_fibre.log)

