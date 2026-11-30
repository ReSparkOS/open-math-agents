# How much random deletion can certify for product windows

**PROVED ON PAPER.** For a Cartesian product of intervals inside an admissible torus tile, randomizing the slope and offset, independent thinning, and subtracting one point per surviving progression can certify at most \(8\sqrt N/(3\sqrt3)\) points. The bound holds in every dimension, and the order \(\sqrt N\) is attained already by a fixed interval. A product of unions of a bounded number of intervals still has a polynomial loss. A separate estimate below applies to windows without product structure.

## The thinning parameter

Let \(U\subseteq\mathbb T^d\) be measurable, \(\mu=|U|>0\), and \(\Lambda(U)=\int 1_U(x)1_U(x-t)1_U(x+t)\,dx\,dt\), using Haar probability measure. Take \(N\ge4\) and \(T=\lfloor(N-1)^2/4\rfloor\). After keeping each visit with probability \(r\in[0,1]\), the first-moment certificate per integer is

\[
 \alpha_r=r\mu-\frac TN r^3\Lambda(U).
\]

The integer initial points supply exactly \(T\) nonconstant progressions in increasing order. For each one, a uniform slope and offset give a uniform middle and uniform independent step on the torus. The three indices survive independent thinning with probability \(r^3\). Writing \(\alpha=\max_{0\le r\le1}\alpha_r\), optimization of this cubic over \(r\ge0\) and \(T\ge N^2/16\) give

\[
\alpha\le\min\left\{\mu,\ C_0\frac{\mu^{3/2}}{\sqrt{N\Lambda(U)}}\right\},
\qquad C_0=\frac{8}{3\sqrt3}.
\tag{1}
\]

These statements bound the numerical guarantee from subtracting the expected total number of progressions. Multiple progressions may be removed by a single deletion. [General progression-mass and deletion argument](Progression-mass-and-random-deletion.md)

## Cartesian windows

**PROVED ON PAPER.** Write \(U=\prod_{i=1}^d E_i\). Let \(E_i\) be covered up to null sets by \(J_i\ge1\) intervals contained in \(E_i\), and put \(J=(\prod_i J_i)^{1/d}\). For any single such set \(E\) of length \(p\) with \(j\) intervals, the overlap of \(E,E-t,E+t\) has length at least \((p-2j|t|)_+\) for \(-1/2\le t\le1/2\). Indeed moving the intervals by \(t\) loses at most \(j|t|\) of their original union in each direction. Integration gives \(\Lambda(E)\ge p^2/(2j)\). The product integral factors, so

\[
\Lambda(U)\ge\frac{\mu^2}{(2J)^d},\qquad
\alpha\le\min\left\{\mu,\ C_0\sqrt{\frac{\mu(2J)^d}{N}}\right\}.
\tag{2}
\]

Suppose \(\mu\le e^{-\lambda d}\), \(\lambda>0\). Put \(c=\log(2J)\). If \(c\ge\lambda\), split at \(d=(\log N)/(c+\lambda)\): below that dimension use the second bound in (2), and above it use the first. If \(c<\lambda\) the second bound is already at most \(C_0N^{-1/2}\). Together they give

\[
 \alpha\le C_0\,N^{-\min\{1/2,\lambda/(\lambda+\log(2J))\}} .
\]

When the nonempty product is contained in a torus tile with admissible midpoint height, each \(E_i\) inherits a height by fixing one point in every other factor. Thus \(|E_i|\le1/2\) by the circle theorem, and \(\lambda=\log2\) is available. For \(J=1\), (2) gives \(N\alpha\le C_0\sqrt N\). A fixed interval of length \(0<p<1/2\) has exactly \(\Lambda=p^2/2\) since precisely one of the two possible midpoints of every pair of interval endpoints belongs to the interval. Taking \(r=\sqrt{N p/(3T\Lambda)}\), which is at most one for large \(N\), gives \(N\alpha\) of order \(\sqrt N\). [Circle height theorem](Circle-and-planar-obstructions.md)

**PROVED ON PAPER.** A polynomial bound for Cartesian windows also holds without any tile or dimension-density hypothesis if \(J_i\le J_*\) throughout. Set \(\varphi=(1+\sqrt5)/2\) and

\[
 \gamma=\max\{4,\ 2+\log(2J_*)/\log\varphi\}.
\]

For \(p\le1/\varphi\), the interval bound gives \(\Lambda(E)\ge p^2/(2J_*)\ge p^\gamma\). For \(p\ge1/\varphi\), the random points \(x,x-t,x+t\) are pairwise independent on the circle: the respective two-coordinate homomorphisms are surjective and preserve Haar probability. Inclusion-exclusion on their failures gives \(\Lambda(E)\ge1-3(1-p)+2(1-p)^2=p(2p-1)\), since three simultaneous failures are contained in two. On this range \(2p-1-p^3=(1-p)(p^2+p-1)\ge0\). Hence \(\Lambda(E)\ge p^4\ge p^\gamma\) as well. Tensorization gives \(\Lambda(U)\ge\mu^\gamma\). Applying (1) separately for \(\mu\le N^{-1/(\gamma-1)}\) and for larger \(\mu\) yields \(\alpha\le C_0N^{-1/(\gamma-1)}\).

## Windows without product structure

**PROVED ON PAPER.** Let \(K_i\) bound the average, over the other coordinates, of the number of intervals needed to cover each section of the actual window \(U\), up to null sets, with intervals contained in that section. Count a whole circle as one interval. Hence \(K_i\ge\mu\). Write \(R=(\prod_i K_i)^{1/d}/\mu\). Integrating the overlap lower bound \((\mu-2\sum K_i|t_i|)_+\) over the torus gives

\[
 \Lambda(U)\ge\frac{\mu}{(d+1)!\,R^d}.
\tag{3}
\]

The supporting cross-polytope fits in the standard torus cube since \(\mu/(2K_i)\le1/2\). Each orthant is a simplex, and integration of the linear function gives (3). [General proof](Progression-mass-and-random-deletion.md)

Assume \(\mu\le e^{-\lambda d}\) and \(R\le C d^a\) for fixed \(\lambda>0,C\ge1,a\ge0\). Let \(L=\log N\) and \(w=-\log\alpha\). By (1), (3) and \((d+1)!\le(2d)^d\),

\[
 L\le2w+d\big[(1+a)\log d+\log(2C)\big]+2\log C_0.
\]

Since \(d\le w/\lambda\), for \(w\le L\) one may replace \(\log d\) on the right by \(\log\max(1,L/\lambda)\). The resulting bound holds also for \(w>L\):

\[
w\ge\frac{L-2\log C_0}
 {2+\lambda^{-1}\big[(1+a)\log\max(1,L/\lambda)+\log(2C)\big]}.
\]

In particular \(w\ge(\lambda/(1+a)-o(1))\,\log N/\log\log N\). Relative section complexity \(R\) is measured against the mass of the window after restriction; complexities of its ambient tile alone need not supply this hypothesis.

**PROVED ON PAPER.** A different hypothesis applies to a single height window inside a product of low-dimensional tiles. Suppose \(\mu\le e^{-\lambda d}\) and \((\prod_i K_i)^{1/d}\le C e^{-\lambda d}\) for fixed \(C\ge1\). Write \(u=-\log\mu\le w\), so \(\log R\le w-\lambda d+\log C\). From (1) and (3),

\[
 L\le 2w+2\log C_0+d\log(2Cd)+d(w-\lambda d)
 \ \le\ \frac{w^2}{4\lambda}+O_{\lambda,C}(w\log(2+w)).
\]

Here \(d(w-\lambda d)\le w^2/(4\lambda)\) by completing the square and \(d\le w/\lambda\). Therefore \(w\ge(2\sqrt\lambda-o(1))\sqrt{\log N}\).

For example, take a product of admissible blocks of dimensions at most \(b\) with their coordinate interval-cover integrals all bounded by \(K\). A bounded midpoint-convex height on the product restricts to a convex function on each coordinate interval, so a single window cuts that interval into at most two intervals, up to endpoints. All the other blocks must be occupied. With \(\rho=0.841435\) from the dimension-uniform tile-density bound, the actual window has \(K_i\le 2K\rho^{d-b}\) and \(\mu\le\rho^d\). This supplies the last corollary with \(\lambda=-\log\rho\), \(C=\max(1,2K\rho^{-b})\), including when the height couples different blocks. [Tile-density bound](Finite-group-transfer-and-density-limit.md) · [Height-window section bound](Short-torus-returns-and-heavy-height-slabs.md)

**COMPUTED.** The exact checker integrates the one-dimensional progression mass for every nonempty union of cells on circle grids of sides 1 through 10. It checks the interval and pair-independence bounds, the full single-interval formula, and the count of integer progressions used in (1). [Verifier](../work/phase20_product_window_deletion.py)
