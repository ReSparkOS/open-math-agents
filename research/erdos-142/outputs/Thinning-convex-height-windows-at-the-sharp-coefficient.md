# Thinning visits to convex height windows preserves the leading coefficient

**PROVED ON PAPER.** Let a fixed planar tile of area \(0<\theta<1\) have a partition into \(C\) convex physical charts, up to a fixed null set. In each chart of its \(k\)-fold product, select at most \(J\) **pairwise disjoint** differences \(O\setminus K\) of nested convex sets. Write \(U\) for their union, \(\mu=|U|\), \(D=2k\) and \(q=\theta^k\). This includes a union of \(J\) half-open intervals in any fixed, chartwise quasiconvex height, since overlapping score intervals can be merged first.

Fix any slope \(b\) on the \(D\)-torus. At Haar-uniform starting offset \(x\), let \(A_x\) be any measurable selection of an ordinary three-term-progression-free subset of the visiting indices \(0\le n<N\). It may be optimized after seeing all the visits. Suppose \(\mathbb E_x |A_x|\ge\kappa N\mu\) for \(0<\kappa\le1\). Choose any integer \(\ell\ge3\) with \(r_3(\ell)/\ell\le\kappa/4\). For a constant depending only on the planar tile area and chart count,
\[
 \boxed{\displaystyle
 \mu\le C_{\theta,C}\,J\,\kappa^{-2}(D+1)^5\ell^2\,
                 \theta^k N^{-2/(D+1)}.} \tag{1}
\]
The expected output density also obeys (1). Selective deletion can retain a fixed fraction, or even any inverse polylogarithmic fraction, without improving the single-window leading coefficient when \(\log J=o(\sqrt{\log N})\).

## A different return for each convex patch

For any convex \(V\subset[0,1)^D\) of volume \(v>0\), use \(s=1/(D(\ell-1))\) and put \(P=\lfloor\kappa N/(4\ell)\rfloor\). If \((P+1)s^Dv>1\), two of the \(P+1\) torus translates of \(sV\) by \(0,b,\ldots,Pb\) overlap. Thus \(jb=s(u-w)\) modulo the lattice for some \(1\le j\le P\) and \(u,w\in V\). The sets \((1-s)V+sw\) and \((1-s)V+su\) lie in \(V\) and are translates by \(jb\). Consequently
\[
 |(V+jb)\setminus V|\le[1-(1-s)^D]v\le Dsv.
\]
The contraction takes place inside the physical cube, so its torus volume is exactly \(s^D v\).

Split each residue class modulo \(j\) in \([0,N)\) into blocks of \(\ell\) successive indices at step \(j\), followed by a remainder. Each full block retains at most \(r_3(\ell)\) visits to \(V\). Its chance of having a visit is at most \(v+(\ell-1)|(V+jb)\setminus V|\), by adding the consecutive translates one at a time. Fewer than \(\ell\) indices remain per residue class. Thus
\[
 \frac{\mathbb E |A_x\cap\{n:x+nb\in V\}|}{N}
 \le \frac{r_3(\ell)}{\ell}(v+(\ell-1)Dsv)
       +\frac{(\ell-1)P}{N}v
 \le \frac{3\kappa}{4}v. \tag{2}
\]
Hence a convex patch either obeys (2) or has volume
\[
 v\le v_0=\frac{1}{(P+1)s^D}
 \le \frac{4\ell[D(\ell-1)]^D}{\kappa N}.
\]
The slope stays fixed while the integer step adapts to each patch.

## From convex patches to the sharp coefficient

Set \(R=2D(D+1)\). For \(0<r\le1/16\) with \(32DRr^2\le1\), each full-dimensional convex hole \(K\) has an outer polytope with at most \(F=2D(3/r)^{D-1}\) faces and excess volume at most \(64DRr^2|K|\). [Proof of the polytope estimate](Nested-convex-shells-and-integer-visit-density.md)

Number the defining halfspaces of this polytope. Split its exterior inside \(O\) by the **first** failed halfspace, intersecting the strict exterior of that halfspace with \(O\) and each earlier halfspace. These convex patches are disjoint. The collar is the part of \(O\setminus K\) inside the polytope. There are at most \(J C^k F\) patches overall. Their volumes sum to at most \(\mu\), and the total collar volume is at most \(64DRr^2 Jq\). A zero-volume hole may be omitted up to a null set, and zero-volume outer sets contribute no visits on average. Each construction fixes its windows before averaging over the offset.

Add (2) over the large patches. Bound retained visits in small patches or collars by all visits there, whose expected count is exactly \(N\) times their volume. The retention hypothesis yields
\[
 \frac{\kappa}{4}\mu
 \le J\left[64DRr^2 q+
  \frac{8D\ell\,3^{D-1}[D(\ell-1)]^DC^k}{\kappa N r^{D-1}}\right].\tag{3}
\]
Let \(K_0=8D\ell\,3^{D-1}[D(\ell-1)]^D C^k/\kappa\), and choose \(r=(K_0/(Nq))^{1/(D+1)}\). When admissible, this gives \(\mu\le(4J/\kappa)(64DR+1)qr^2\). If either upper restriction on \(r\) fails, the trivial \(\mu\le q\) gives the same estimate with an absolute constant, since \(1\le(256+32DR)r^2\). Finally
\[
 (K_0/q)^{2/(D+1)}
 \le c_{\theta,C}(D+1)^2\ell^2\kappa^{-2/(D+1)} .
\]
Here \(D=2k\ge2\). Using \(DR=O((D+1)^3)\) and \(1+2/(D+1)\le2\) proves (1).

Put \(\beta=\log_2(1/\theta)\). Suppose \(\log J+\log(1/\kappa)+\log\ell=o(\sqrt{\log N})\). On a sequence with log-density loss \(O(\sqrt{\log N})\), the trivial bound \(\mu\le\theta^k\) forces \(k=O(\sqrt{\log N})\). Hence the polynomial factor costs \(o(\sqrt{\log N})\). Applying arithmetic–geometric mean to \(\beta(k+1/2)+(\log_2 N)/(k+1/2)\) gives
\[
 \log_2(1/\mu)\ge (2\sqrt{\beta}-o(1))\sqrt{\log_2 N}.
\]
The one-slab lower construction attains this leading coefficient when the same tile has the global modular chord-height property required by the positive transfer.

For fixed \(\kappa\), Roth's theorem allows a constant \(\ell\). Write \(L_\kappa=\log(4/\kappa)\). Bloom–Sisask's \(1/9\) bound permits \(\log\ell=O(L_\kappa^9)\), hence any \(L_\kappa=o((\log N)^{1/18})\). Raghavan's \(1/6\) bound with its logarithmic correction permits \(\log\ell=O((L_\kappa\log(2+L_\kappa))^6)\), so it suffices that \(L_\kappa\log(2+L_\kappa)=o((\log N)^{1/12})\). [Bloom and Sisask](https://arxiv.org/abs/2309.02353) · [Raghavan, v3](https://arxiv.org/abs/2603.27045v3)

**Overlap and sampling.** If the original shells overlap with multiplicity at most \(m\) almost everywhere, the large-patch volumes sum to at most \(m\mu\). Run the patch argument with threshold \(\kappa/m\). The large patches still contribute at most \(3\kappa\mu/4\) after summation. Thus (1) holds with \(\kappa\) on its right replaced by \(\kappa/m\), using \(\ell\) chosen for that smaller threshold. For overlapping arbitrary shells one may always take \(m=J\). Disjoint score intervals give \(m=1\). The proof allows a random slope independent of the Haar starting offset and windows depending measurably on the slope. Condition on the slope, average the upper bound on retained count proved just before (3), then invoke the global retention hypothesis. In this case \(\mu\) denotes the mean window volume. If on an offset event of probability \(g\) a fixed window yields conditional mean retained count at least \(\kappa N\mu\), use \(g\kappa\) in (1). Individual exceptional offsets remain outside this averaging assertion.

**COMPUTED.** Take two disjoint rectangles of dimensions \(27/37\) by \(4/37\) and \(4/37\) by \(27/37\), slope \((1,9)/37\), and \(N=37\). Among steps 1 through 9, their best contraction scales are \(1/4\) at step 4 and \(1/3\) at step 1. No single step reaches scale \(1/3\) on both. All 1,369 equal-area offset pixels give an exact Haar average of \(6507/1369\) retained indices for optimal thinning of the union. Using the exact short-block cap counts at lengths 3 through 12 gives an upper bound of \(6748/1369\) when the steps can differ, versus \(6996/1369\) for the best common step among those tested. [Checker](../work/phase33_deep_retention.py) · [Transcript](../work/phase33_deep_retention.log)
