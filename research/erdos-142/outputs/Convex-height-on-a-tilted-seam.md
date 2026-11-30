# Convex heights and a position-dependent third tag

**LEAN-CHECKED.** Suppose a planar patch has base coordinates in the unit square and has no new midpoint between two old endpoints. Give its sites a bounded measurable rank \(J\in[\eta,1]\), with \(\eta>0\). On each mixed return require \(2J_m\le J_e\), where \(m\) is the new midpoint and \(e\) the new endpoint. On each all-new row require ordinary midpoint identities in both base coordinates, the one-quarter chord identity, and \(2J_m\le J_x+J_z\). These hypotheses, together with the measurable disjoint support and the existing certificate on the old tile, imply the usual physical squared-chord certificate and its integer lower bound. For all-new rows the rank contribution is nonnegative since squaring preserves order on the nonnegative reals and is convex. [Lean transfer](ConvexPatchTransfer.lean) · [Kernel transcript](../work/phase37_tag_masks_convex_transfer.log)

**LEAN-CHECKED.** A suitable rank is \(J=F(Y,d)=d(Y/d)^k\) for positive denominators \(d\) and nonnegative levels \(Y\). For \(k\ge1\) the function is decreasing in \(d\) and jointly convex. Thus an ordinary affine \(Y\) and a positive concave denominator on the base give the required all-new inequality. If \(d\in[l,h]\) and the ratio \(Y/d\) increases by a factor \(r>1\) from every mixed midpoint to its new endpoint, any \(k\) with \(lr^k\ge2h\) gives the doubling condition. A finite maximum of powered perspectives also arises by taking the minimum of affine denominators with the same numerator and power. [Lean inequalities](SeamPerspectiveRank.lean) · [Kernel transcript](../work/phase37_tag_masks_perspective.log)

## Selecting the third tag

**PROVED ON PAPER.** Let \(a<X<b\) be the seam interval and put \(E=2b-1\). Suppose the physical old-row check has separated the mixed returns into two cases. In the first, \(Y_e>2Y_m\). In the second, arising only from the new tag \(01\), one has \(X_m>(1+X_e)/2\) and \(Y_m<E-X_e\). For an increasing positive denominator \(\phi\) with global spread \(h/l<2\), any \(1<r<2l/h\) handles the first case. In the second case it suffices to retain the tag where

$$Y_e\,\phi((1+X_e)/2)\ \ge\ r(E-X_e)\,\phi(X_e).$$

For example, at \(a=1/2\), \(b<0.796\) and \(E<0.6\), choose \(\phi(X)=X-1/5\). For \(X_e\le E\), one has \(\phi(X_e)/\phi((1+X_e)/2)\le2/3\). The affine guard \(Y_e\ge(67/100)(E-X_e)\) pays for \(r=201/200\); the first case uses \(2(3/10)>(201/200)(149/250)\). The exponent \(300\) suffices for doubling. These arithmetic criteria assume the stated two physical return alternatives. [Exact inequalities](SeamPerspectiveRank.lean)

## One kink suffices for the global denominator-spread test

**PROVED ON PAPER.** Assume \(a<E\le(1+a)/2\) and require \(\max\phi/\min\phi\le H\), \(H\ge1\). Normalize any positive concave denominator by \(\phi(a)=1\) and set \(s=(\phi(E)-1)/(E-a)\). If \(s>0\), take \(\psi(x)=\min(H,1+s(x-a))\). Every risky comparison has \(a\le X_e\le E\le X_m\). On \([a,E]\) the chord of \(\phi\) lies below \(\phi\). Beyond \(E\) its continuation lies above \(\phi\), and \(\phi\le H\) there. Consequently \(\psi(X_e)/\psi(X_m)\le\phi(X_e)/\phi(X_m)\) for every such pair. If \(s\le0\), the same two chord comparisons give \(\phi(X_e)\ge\phi(X_m)\), and a constant denominator suffices. The argument accommodates denominators which initially rise and later fall.

For any *particular* \(a\le x<m\), concavity also gives

$$\frac{\phi(x)}{\phi(m)}\ \ge\ \frac1H+
       \left(1-\frac1H\right)\frac{x-a}{m-a}.$$

Indeed \(\phi(x)\ge(1-\lambda)\phi(a)+\lambda\phi(m)\) for \(\lambda=(x-a)/(m-a)\). A line rising from \(1\) to \(H\) at \(m\) and remaining constant thereafter attains equality for this pair. Different pairs may require different kink locations. This reduces optimization of the sufficient ratio tests to one slope under a prescribed global spread. It places no upper bound on the area obtainable with unrestricted heights or with sharper physical return information.
