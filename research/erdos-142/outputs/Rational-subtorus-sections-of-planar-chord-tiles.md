# Rational subtorus sections of planar chord tiles

**PROVED ON PAPER.** Let \(S_i\subset\mathbb T^2\), \(1\le i\le k\), have planar inner Haar measure at most \(\theta\), where \(1/4\le\theta\le1\). Suppose each tile has a real height satisfying, on every occupied modular row \(x+z=2y\),
\[
 h_i(x)+h_i(z)\ge2h_i(y),\qquad
 h_i(x)+h_i(z)>2h_i(y)\quad\text{if }x\ne z.
\]
For every translate \(L\) of a closed connected \(r\)-dimensional subtorus in \((\mathbb T^2)^k\), its normalized inner Haar measure obeys
\[
 \boxed{\displaystyle
 m_{L,*}\!\left(L\cap\prod_{i=1}^kS_i\right)
 \ \le\ \theta^{\lfloor r/2\rfloor}2^{-(r\bmod2)}
 \ \le\ \theta^{r/2}.} \tag{1}
\]
For measurable sections this is the usual relative volume. The conclusion applies to every coset, including an individual coset of zero ambient measure. Heights can differ by tile and may be nonlinear, unbounded or nonmeasurable.

## The effect of each planar coordinate

First take compact tiles. Put \(H=L-x_0\), with its probability Haar measure. In a fixed order, let \(H^{j-1}\) be the closed subgroup of \(H\) on which its first \(j-1\) planar projections vanish. Write \(K_j=\pi_j(H^{j-1})\subset\mathbb T^2\). Conditional on the earlier coordinates, the next one has Haar measure on a translate of \(K_j\). For the precise integration identity, let \(B(x)\) be the indicator of membership in the previous tiles on the coset \(L\). Translating by \(u\in H^{j-1}\) fixes \(B\). Thus the integral of \(B(x)1_{S_j}(\pi_jx)\) equals the integral of
\[
 B(x)\int_{H^{j-1}}1_{S_j}(\pi_jx+\pi_j u)\,du .
\]
The pushforward of probability Haar measure in the inner integral is probability Haar measure on \(K_j\).

The dimension \(d_j=\dim K_j\) is the increase in rank when the \(j\)-th planar projection is appended. In integer coordinates, write \(H\) as the image of an integer matrix on a torus and reduce the matrix of the earlier projections to Smith normal form. Its kernel is a finite group times a torus. The image of the free part under the next projection has dimension equal to the matrix rank increment, and the finite part contributes at most finitely many translates. Equivalently, subtract the dimensions of two successive kernels. In particular \(d_j\in\{0,1,2\}\) and \(\sum_j d_j=r\).

- An increase of two gives \(K_j=\mathbb T^2\), with occupancy at most \(\theta\).
- An increase of one gives finitely many equally weighted translates of a connected circle. Write its direction using a **primitive** vector \(v\in\mathbb Z^2\). Then \(t\mapsto y_0+tv\) is an injective affine parametrization from the unit circle, preserving normalized Haar measure and all midpoint equations. Unequal endpoint parameters have distinct images. Equal endpoints, including a midpoint displaced by half a period, inherit the weak inequality. When both of the corresponding order-two lifts are present, applying the two weak inequalities in reverse order makes their heights equal. Thus the height pulled back along this parametrization satisfies exactly the hypotheses of the sharp circle theorem, which bounds occupied length by \(1/2\) on each component. Using a multiple of the primitive vector could identify distinct endpoints and would invalidate the strictness argument. [Lean-checked circle theorem](CircleHeightOptimum.lean) · [Circle proof and scope](Circle-and-planar-obstructions.md)
- A zero increase gives the bound 1, including when the finite fibre has only one point.

Successively applying these bounds gives \(\theta^{n_2}2^{-n_1}\), where \(n_i\) counts the increases equal to \(i\). Since \(r=2n_2+n_1\), every pair of one-dimensional increases costs at most \(1/4\le\theta\). This proves (1) for compact tiles. It also gives a sharper bound when a particular projection order has many one-dimensional increases.

For arbitrary tiles, take any compact subset \(E\) of \(L\cap\prod_i S_i\). Its projections \(\pi_i(E)\) are compact subsets of \(S_i\) of planar measure at most \(\theta\), and inherit the original pointwise inequalities. The compact case bounds \(m_L(E)\). Taking the supremum over compact \(E\) proves the inner-measure version. This step avoids assuming that restricting a completed-measurable planar set to one specified circle gives a measurable set there.

**Finite fibres.** For an increase of zero, if \(K_j\) has order \(n\) and exactly \(e\) elements killed by 2, its factor can be replaced by \((n+e)/(2n)\). In a translate of this group take an occupied point \(y\) of maximum height. Reflect the occupied set about \(y\). Every point of intersection is a fixed point, since two distinct reflected endpoints contradict maximality at the middle. There are exactly \(e\) fixed points, giving the factor by inclusion–exclusion. For example, the graph \(L=\{(3z,z):z\in\mathbb T^2\}\) has a nine-point second fibre. In fact at most four of its points are occupied: any complete line in \(\mathbb F_3^2\) gives three contradictory strict inequalities upon summing them. Five occupied points would determine ten pairs, whereas each of the four directions could account for at most two disjoint pairs. This gives \(4\theta/9\) in this example.

## Exact volumes on the 358-trapezoid witness

**COMPUTED.** Let \(S\) be the certified union of 358 open trapezoids and let \(f(x)\) be the length of its vertical section. Its planar area is \(\theta=\int f>0.297134891171\). On \((273/500,18/31)\), the sum of the section widths is identically \(1/2\), as checked directly from the rational trapezoids. [Trapezoid list](RidgeAreaFineWindow.lean) · [Area and physical admissibility](Ridge-fine-integer-lower-bound.md)

| Rank-three section in \((\mathbb T^2)^2\) | Relative Haar measure | Certified interval |
|---|---|---|
| \(((x,y),(x,z))\) | \(\int f(x)^2\,dx\) | \([0.131727569376,0.131727569377)\) |
| \(((2x,y),(x,z))\) | \(\int f(2x)f(x)\,dx\) | \([0.097929751882,0.097929751883)\) |
| \(((x,y),(9/16,z))\) | \(\theta/2\) | \([0.148567445585,0.148567445586)\) |

The second example has two equally weighted conditional vertical circles above each value of its first planar projection. For comparison, \(\theta^{3/2}\) lies in \([0.161968469341,0.161968469342)\). The checker uses rational arithmetic, splitting the first coordinate at all trapezoid endpoints, and at their half-preimages for the second example. It verifies the area by the existing disjoint-section audit, independently recomputes \(\int f^2\) by multiplying every pair of active trapezoid widths, and certifies the square-root interval by squaring its endpoints. [Checker](../work/phase33_subtorus_fibres.py) · [Exact fractions and transcript](../work/phase33_subtorus_fibres.log)

For independent full planar factors the even-rank bound is attained with this same tile. At odd rank, take \(\lfloor r/2\rfloor\) independent full factors and one vertical circle at \(x=9/16\), pinning any remaining factors at occupied points. Its measure is exactly \(\theta^{\lfloor r/2\rfloor}/2\), proving sharpness of the first inequality in (1) for the certified footprint at every rank.

The measure here is normalized Haar on the entire coset. A finite orbit need not sample it uniformly. For example, the closed semicircle \([0,1/2]\) with height \((2x-1/2)^2\) includes both points of its order-two orbit and has Haar length \(1/2\). Thus even the sharp one-dimensional volume bound allows a particular finite sample to be fully occupied.
