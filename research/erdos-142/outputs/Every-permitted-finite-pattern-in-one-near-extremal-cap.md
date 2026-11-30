# Every permitted finite pattern occurs abundantly in one near-extremal progression-free set

**PROVED ON PAPER.** Fix \(k\ge3\). Write \(\rho_p=r_3(\mathbb F_p)/p\) for the maximum density of a three-term-progression-free set on a prime cycle. For all sufficiently large primes \(p\), every progression-free \(A\subset[0,p/32)\) extends to a progression-free \(C\subset\mathbb F_p\) such that **every** \(k\)-element progression-free set \(T\subset\mathbb F_p\) satisfies
\[
 \#\{(x,d)\in\mathbb F_p\times\mathbb F_p^\times:x+dT\subset C\}
       \ \ge\ c_k\,\rho_p^k\,p^2.                                      \tag{1}
\]
The same \(C\) works for all these \(T\), even shapes whose coefficients change with \(p\). The count is of affine maps. Counting distinct image sets instead divides by the size of the affine stabilizer, at most \(k(k-1)\). The positive constant depends only on \(k\). No numerical value is claimed.

For an integer extremizer on \([0,N)\), take a prime \(32N<p<64N\). The extension contains the entire supplied set. If \(\alpha=|C|/p\) and \(u_N=\log(N/r_3(N))\), then
\[
                    u_N\le\log(1/\alpha)\le u_N+\log64.                  \tag{2}
\]
The upper inequality follows by containment, the lower by averaging the intersection of any cyclic cap with a translated interval of length \(N\). Thus \(\rho_p\ge\alpha\), and (1) gives a fixed fraction of the random-density prediction \(\alpha^k p^2\). For three points the only excluded distinct shapes \(\{0,1,s\}\) have \(s=-1,2,1/2\). The full integer upper bound remains open.

## Building finitely many regions for all shapes

Use the circle \(\mathbb T=\mathbb R/\mathbb Z\), sampled at \(x/p\). A region below is an interval that will contain \(k\) small subintervals, one for each coordinate. The regions can be allocated sequentially without knowing their total number. Take centers \(1/3+e_i\), \(e_i=16^{-i}/100\) for \(i\ge1\), and radii \(e_i/20\). No progression can use two different regions. In a mixed row \(x+z-2y\), the coefficients of the points in the region with largest \(e_i\) have nonzero sum of absolute value at least one. Their center contribution is at least \(e_i\) in magnitude after subtracting \(1/3\); all smaller center contributions total at most \(4e_i/16\), and all interval errors at most \(4e_i/20\). There is no wraparound in this narrow cluster. A mixed row between \(A\) and this cluster has main residual \(\pm1/3\) or \(\pm2/3\), with total error at most \(4/32\). Inside \(A\) a modular progression is an ordinary one.

Order a candidate shape as \(t=(t_1,\ldots,t_k)\), normalized to \(t_1=0,t_2=1\). A forbidden row vector means \(e_i-e_j\) for \(i\ne j\) or \(e_i+e_l-2e_j\) for indices not all identical; here \(e_i\) denotes a coordinate unit vector. Legality says every such vector has nonzero dot product with \(t\) modulo \(p\).

Build a finite tree of rational subspaces \(L\subset\{w\in\mathbb Q^k:\sum_iw_i=0\}\), starting at \(L=0\). A shape visits \(L\) only if \(w\cdot t=0\bmod p\) for every \(w\in L\cap\mathbb Z^k\). Discard nodes containing a forbidden row vector. At a remaining node write \(V=L^\perp\subset\mathbb R^k\) and \(H=(V+\mathbb Z^k)/\mathbb Z^k\), a connected subtorus. Its annihilator is \(L\cap\mathbb Z^k\), and \(V\) contains the vector of ones. The rational subspace \(V\) has an integer vector \(v\) on which all the forbidden rows are nonzero: finitely many proper hyperplanes cannot cover \(V\), and rational points are dense in \(V\).

Allocate \(k\) fresh regions to this node. In each region with center \(a\), put small disjoint intervals around the \(k\) coordinates of \(a\mathbf1+\lambda v\), using a sufficiently small positive \(\lambda\). This tuple belongs to \(H\). The intervals can have positive widths small enough that the residuals of all nonconstant label rows stay unequal to zero modulo one, even when labels repeat. A progression drawn from these intervals has all its sites in the same interval. These choices are fixed **before** creating the node's children.

In each region take a product \(F\) of continuous interval bumps, one per coordinate, supported in the chosen intervals, between zero and one and positive at the chosen tuple. Its Haar integral on \(H\) is positive since a nonempty relatively open subset of \(H\) has positive Haar measure. Uniformly approximate \(F\) by a trigonometric polynomial supported on integer frequencies \(\|w\|_\infty\le D_L\), to less than one quarter of that integral. A common finite cutoff works for all \(k\) regions. This follows, for example, by Fejér approximation of the individual continuous bumps. The integral of a character over \(H\) is one for \(w\in L\) and zero otherwise.

For a shape visiting \(L\), average the same character over \(((x+t_i d)/p)_{i=1}^k\), for uniform \(x,d\in\mathbb F_p\). The result is one if \(\sum w_i=0\) and \(w\cdot t=0\bmod p\), and zero otherwise, for \(p>kD_L\). If all these frequency averages up to \(D_L\) agree with those for \(H\), each region has at least \(b_Lp^2\) candidate embeddings, with \(b_L>0\) depending only on this node. Their coordinates lie in distinct intervals, so \(d\ne0\).

In the remaining case some frequency \(w\notin L\) of norm at most \(D_L\), with zero coordinate sum, satisfies \(w\cdot t=0\bmod p\). Create a possible child \(\operatorname{span}_{\mathbb Q}(L,w)\) for each such zero-sum integer vector outside \(L\). For all sufficiently large primes the shape visits that child. Indeed adjoining \(w\) to an integer lattice basis of \(L\cap\mathbb Z^k\) generates a subgroup of finite index in the child's integer lattice. For primes not dividing this fixed index the new congruences imply those of the full lattice. A child containing a forbidden row cannot be visited by a legal shape.

This tree is finite independently of \(p\). Each node has finite branching and each edge increases dimension. Dimension \(k-1\) gives the full zero-sum subspace and is discarded. All finite-index exclusions and cutoff requirements therefore concern finitely many primes. Every legal shape eventually has \(k\) separate regions with at least \(b_k p^2\) embeddings in each, for a common \(b_k>0\), the minimum over the finitely many surviving nodes. No relation bound on the original shape was assumed.

## Simultaneously retaining the embeddings

Take a maximum cyclic cap \(S\) of density \(\rho=\rho_p\). In **each** coordinate interval in the entire tree keep its intersection with an independent uniform invertible affine image of \(S\). Adjoin \(A\). This union is always progression-free by the separation of the regions, the label-row condition within each region, and the cap property of each individual image.

Fix a shape and one of its successful regions. The number \(Y\) of surviving candidate maps has mean at least \(b_kp^2\rho^k\). Two different embeddings can agree in at most one corresponding coordinate since distinct affine maps agree at most once. If no coordinates agree, the joint survival probability is at most \(\rho^{2k}\). In fact the mask in any one interval samples two distinct sites without replacement, and different intervals have independent masks. If exactly one coordinate agrees, the joint probability is at most \(\rho^{2k-1}\). There are at most \(kp^3\) such ordered pairs of embeddings, since for a fixed map and coordinate the second map has at most \(p\) choices. Identical maps contribute at most \(p^2\rho^k\). Thus
\[
 \Pr\{Y< b_kp^2\rho^k/2\}
   \ \ll_k\ (p\rho)^{-1}+(p^2\rho^k)^{-1}.                        \tag{3}
\]
The implied constant includes \(b_k^{-2}\). The elementary Behrend lower bound on a short integer interval implies \(\rho=p^{-o(1)}\). The right side of (3) is \(p^{-1+o(1)}\) for each fixed \(k\). The \(k\) regions for this node are independent. The probability of failure in all of them is \(p^{-k+o(1)}\). There are at most \(p^{k-2}\) normalized ordered shapes. The union bound gives a single realization satisfying (1), with \(c_k=b_k/2\). This proof only uses the size and progression-freeness of the input masks. [Integer density input](https://arxiv.org/abs/2406.12290)

One sequence can satisfy the assertion for **every fixed** \(k\). Allocate disjoint infinite subsequences of the available region indices to \(k=3,4,\ldots\), and build the finite tree for each \(k\) on its own subsequence. Room sizes and constants for any fixed \(k\) now stay fixed. For each finite maximum size all of the preceding high-probability events hold together for all sufficiently large primes. Increase this maximum along a sufficiently slow sequence tending to infinity. The bound (2) is independent of the number of regions. This diagonal argument supplies no useful rate for increasing \(k\).

## Translation-invariant systems of forms

**PROVED ON PAPER.** Let \(W\subset\mathbb F_p^k\) be any linear subspace containing \(\mathbf1\). Suppose that no equality or nonconstant progression row among its coordinates vanishes identically on \(W\). A uniform element of \(W\) lies outside all the associated hyperplanes with probability at least \(1-O(k^3/p)\). Its coordinate set is then a legal shape. Applying a uniform common dilation and translation preserves the uniform law on \(W\). By (1), conditioned on any legal tuple, the probability that this random affine image lands in \(C^k\) is at least \(c_k\rho_p^k\). Consequently
\[
                    |W\cap C^k|/|W|\ \ge\ (1-O(k^3/p))c_k\rho_p^k.       \tag{4}
\]
This is uniform over \(W\). Independent uniform parameters in a system of linear forms induce the uniform measure on its image, so (4) applies directly when that image meets the hypotheses. It is a one-sided counting estimate; the constant \(c_k\) need not approach one. Shao studies normalized Gowers uniformity and suppressed progression counts. The argument above concerns exact progression avoidance and simultaneous lower counts for the allowed configurations. [Shao](https://arxiv.org/abs/2611.29676)

## Both bounds for three-point shapes

**PROVED ON PAPER.** There is also a sequence at logarithmic density deficit \(u_N+O(\sqrt{u_N})\) having between \(c\alpha^3p^2\) and \(C_0\alpha^3p^2\) copies of **each** permitted three-point shape and zero copies of each progression shape. Here \(\alpha\) is its actual density, and both constants are absolute.

For this version take the near-extremal cyclic cap \(S\) with every nontranslation affine overlap at most \(K\rho^2p\), where \(\rho=|S|/p\). Retain a translate of its intersection with a short interval of width \(p/32\) containing \(\gg\rho p\) sites as the initial cap, and use independent affine images of \(S\) in the \(k=3\) construction. The proof of (3) still applies because \(\rho=p^{-o(1)}\). The number \(J\) of component images is absolute and \(c'\rho\le\alpha\le J\rho\). [Affine overlap theorem](Uniform-affine-overlaps-in-near-extremal-progression-free-sets.md)

For the upper bound assign the three coordinates to any ordered triple of component images. Passing back to their three seed coordinates gives an equation \(aX+bY+cZ=d\) with \(abc\ne0\) in \(S^3\). At least one pair of coefficients has nonzero sum because the characteristic is odd. Fix the third variable; solutions in the chosen pair are counted by an affine overlap of slope different from one, hence number at most \(K\rho^2p\). There are \(\rho p\) choices for the fixed variable and at most \(J^3\) assignments. Restricting images to their intervals only decreases the count. Together with (3) and the comparison of the densities this proves the assertion.
