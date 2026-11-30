# Random character projections and the ceiling of global distance separation

Let \(S\subset\mathbb T^2\) be a fixed tile of area \(\theta>0\) with a bounded measurable height of oscillation \(B\). Suppose its midpoint gain dominates the squared distance between ordinary representatives of its endpoints. Put \(\beta=\log_2(1/\theta)\), \(L=\log_2p\), and let \(p\) be an odd prime.

**PROVED ON PAPER.** Random linear maps from \(\mathbb F_p^d\) to a higher-dimensional torus remove the half-alphabet restriction on the input. For \(d=\lfloor\lambda L\rfloor\) and \(0<\lambda<4/\beta\), they produce progression-free subsets of the finite vector space of density at least
\[
p^{-2\sqrt{\lambda\beta}-o(1)}.
\]
The full-domain scalar graph follows by the translate-colouring argument below.

## Character map and shell

Choose a \(2k\)-by-\(d\) matrix over \(\mathbb F_p\) with independent uniform rows and regard its outputs divided by \(p\) as torus coordinates. Write \(L_A\) for this homomorphism. For fixed \(v\ne0\), every row evaluated at \(2v\) is uniform over the circle grid, independently. Hence
\[
\Pr(\|L_A(2v)\|_{\mathbb T,\infty}\le r)\le(2r+1/p)^{2k}.
\]
Take \(r=p^{-d/(2k)}/8\). Whenever \(1/p\le r\), the expected number of bad nonzero steps is bounded by \((3/8)^{2k}<1\). Fix a map without such a step.

A Haar translate of the map gives each input uniform torus position, so on average \(p^d\theta^k\) points land in \(S^k\). Take a translate with at least that many points and partition the sums of the block heights into bins of width \(w=r^2/4\). There are at most \(2+kB/w\) bins. A row from a nonzero step in the same bin would have total gain less than \(2w\), but at least one of its coordinate chords has ordinary magnitude greater than \(r\). This contradiction shows that the largest bin is a cap. Its density is at least
\[
\frac{\theta^k}{2+256kB\,p^{d/k}}.
\]
Choosing \(k\) nearest to \(\sqrt{dL/\beta}\) proves the claim. The condition \(\lambda<4/\beta\) ensures \(d/(2k)<1\) by a fixed margin, so \(1/p\le r\) for large \(p\). This projection argument concerns a different dimensional regime from the same-dimensional embedding with a \(p^{-2}\) factor in the published Proposition 3.1. [Elsholtz–Hunter–Proske–Sauermann, Proposition 3.1](https://arxiv.org/html/2406.12290v1#S3)

Thus, whenever \(\lambda<1/(4\beta)\), a cap with density \(p^{-1+\epsilon}\) for fixed \(\epsilon>0\) exists. Cover the group by translates of this cap and label the resulting colour classes injectively with an ordinary integer cap inside \([0,p/2)\), as in the palette construction. The covering requires at most \(p^{1-\epsilon+o(1)}\) colours, whereas available labels number \(p^{1-o(1)}\). This yields a scalar progression-free full graph at input dimension \(d\). [Palette construction](Compressed-finite-field-graphs.md)

Using the certified bound \(2\sqrt\beta<2.646363597\), the attainable fraction is at least \(1/2.646363597^2>0.142791045136\). The integer half-cube embedding with that same coefficient guarantees fractions only up to the root of \(\lambda+2.646363597\sqrt\lambda=1\), between 0.11247627 and 0.11247628. The improvement applies for every sufficiently large prime. [Checked tile and coefficient](Ridge-fine-integer-lower-bound.md)

## A matching obstruction for fixed polygonal tiles

**PROVED ON PAPER.** Suppose \(S\) is a union of \(J\) fixed convex polygons with their interiors included of total union area \(\theta\). Take a single height on \(S^k\) whose gain dominates the total squared chord. The height can couple all blocks. Suppose a width \(w>0\) is declared safe by requiring the minimum squared norm of a representative of \(L_A(2v)\) to be at least \(2w\) for **every** nonzero input step \(v\), independently of which triples the selected window realizes.

If \(m=\lceil p^{d/(2k)}\rceil-1\), then \(m^{2k}<p^d\). For \(m\ge1\), two distinct domain points have images inside the same one of \(m^{2k}\) equal boxes. Their difference equals \(L_A(2v)\) for some \(v\ne0\), since doubling is invertible. Its squared torus distance is at most \(2k/m^2\). Consequently \(w\le k/m^2\le4k p^{-d/k}\) when \(p^{d/(2k)}\ge2\).

Fix all but the first planar coordinate block. On each convex polygon of its remaining section, the planar strong-convexity slab inequality bounds occupied area by \(\pi w/2\). Integrating over the other \(k-1\) blocks bounds every such slab's total Haar mass by \(J(\pi/2)w\theta^{k-1}\). [Radial slab proof](Short-torus-returns-and-heavy-height-slabs.md)

Therefore the mass of even the heaviest slab satisfies
\[
\mu\ \le\ 2\pi J k\,\theta^{k-1}p^{-d/k}.
\]
For \(d\sim\lambda L\), any projected mass at least \(p^{-1+o(1)}\) forces \(k=O(L)\) already from \(\mu\le\theta^k\). Thus \(p^{d/(2k)}\ge2\) eventually. The log-density loss is at least \(k\beta+dL/k-O(\log k)\ge2\sqrt{\beta dL}-o(L)\). This proves the threshold \(\lambda\le1/(4\beta)\) for this particular fixed-tile, single-slab, global-distance argument and Haar offset averaging. The upper bound is on the Haar mass of each slab fixed before choosing an offset. The matching lower bound can use this convention by selecting a heaviest slab in the product tile before translating the group. The upper bound also leaves open averaging the largest occupied bin selected separately at each offset, exploiting exceptional offsets, avoidance of actual supported rows, other tiles and other finite-field constructions. In particular, projection changes alone do not reach \(\lambda=1/4\) for the current finite polygonal tile, whose squared-distance coefficient exceeds two because its area is less than one half.

**COMPUTED.** The checker enumerates every matrix in three small field examples, compares the mean number of short steps against the exact independent-coordinate formula, verifies a concrete projected half-cube cap modulo 29, and brackets the two advertised dimension fractions with rational arithmetic. [Checker](../work/phase31_palette_characters.py) · [Output](../work/phase31_palette_characters.log)
