# At most integer scales, long progressions cannot give a fixed density increment

**PROVED ON PAPER.** Let \(r(n)=r_3(n)\), \(\alpha_n=r(n)/n\). Fix \(\eta>0\) and a nonnegative integer function \(\ell(k)=o(\sqrt{k})\). There is a set of integers \(k\) of natural density one such that, simultaneously for **every** \(2^k\le N<2^{k+1}\), every maximum progression-free set \(A\subset[0,N)\), and every ordinary arithmetic progression \(Q\subset[0,N)\) of length at least \(N2^{-\ell(k)}\), one has
\[
 \frac{|A\cap Q|}{|Q|}\le (1+\eta)\frac{|A|}{N}.
\]
In particular the union of the good dyadic bands has logarithmic density one among integer lengths. One can choose the direction and location after seeing \(A\). The conclusion concerns all exact maxima at those lengths. It complements constructions of individual near-maximizers with uniform densities on other ranges of scales. [Earlier near-maximizer result](Independent-interval-schedules-on-near-extremal-caps.md)

## Counting the exceptional scales

For \(j\ge0\), put \(\beta_j=\alpha_{2^j}\) and \(F_j=\log_2(1/\beta_j)\). Restricting a cap to both dyadic halves gives \(\beta_{j+1}\le\beta_j\). Partitioning an interval of size \(v\) into intervals of size at most \(u\le v\) gives
\[
 \alpha_v\le (1+u/v)\alpha_u.
\]
The final partial interval can be extended into an interval of size \(u\). The elementary Behrend lower bound gives \(F_j=O(\sqrt j)\); the improvement to its constant is unnecessary here. [Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1](https://arxiv.org/abs/2406.12290)

Choose an integer \(r\ge1\) with \((1+2^{-r})^2<1+\eta\) and set
\[
 \tau=\log_2\frac{1+\eta}{(1+2^{-r})^2}>0.
\]
Take integers \(0\le l\), \(l+r\le k\le K\). For \(2^k\le N<2^{k+1}\) and any \(N2^{-l}\le m\le N\), the partition bound applied at both ends gives
\[
  \alpha_m\le(1+2^{-r})\beta_{k-l-r},\qquad
  \beta_{k+1+r}\le(1+2^{-r})\alpha_N.
\]
Consequently \(\alpha_m>(1+\eta)\alpha_N\) forces \(F_{k+1+r}-F_{k-l-r}>\tau\). The difference is a sum of \(l+2r+1\) nonnegative successive increases of \(F\). Summing over \(k\), each increase appears at most \(l+2r+1\) times. Even allowing every initial \(k<l+r\) to be bad, the number of bad exponents between 0 and \(K\) is at most
\[
   l+r+(l+2r+1)F_{K+1+r}/\tau. \tag{1}
\]
For variable \(\ell\), take \(l=\max_{j\le K}\ell(j)=o(\sqrt K)\). The right side is \(o(K)\). The arithmetic progression \(Q\) supports at most \(r(|Q|)\) points since parametrization by its index preserves progressions. This proves the claim. The harmonic weights \(1/n\) over each dyadic band sum to \(\log 2+o(1)\), proving the logarithmic-density statement.

The same count works for gains shrinking with the scale. For example, for all but \(o(K)\) bands with \(k\le K\), every length \(m\in[N/2,N]\) satisfies \(\alpha_m\le(1+K^{-1/4})\alpha_N\). Take \(l=1,\ r=\lceil\log_2(8K^{1/4})\rceil\) in (1), for which \(\tau\gg K^{-1/4}\). This is an upper bound on where an increment strategy can work. It does not determine \(r_3(N)\). An iteration can use shorter progressions or a different ambient structure.

## Compression forces disjoint paths across an exact maximizer

**PROVED ON PAPER.** Let \(A\subset[0,N)\) be any cap, and let \(1\le h\le N/2\). Put \(D=|A|-r(N-h)\). For \(D>0\), the following directed graph on \(A\) contains at least \(D\) vertex-disjoint paths from \(A\cap[N-h,N)\) to \(A\cap[0,h)\). The bound is strongest for maximum \(A\).

* For a pair \(x,x-h\in A\), draw \(x\to x-h\).
* For distinct \(x,y,z\in A\) with \(x<z\), put \(R=x+z-2y\). If \(R=h\), draw both endpoint-to-middle arrows. If \(R=2h\), draw just one of those arrows, choosing either endpoint. When \(R=-h\) or \(-2h\), use the corresponding reverse arrows. No other triples contribute.

Indeed, after removing a separator \(S\) (which may contain terminal vertices), label every remaining vertex reachable from the right terminal set 1, and all others 0. The labels obey every arrow implication. Replace each \(x\) by \(x-h\sigma(x)\), where \(\sigma(x)\) is its label. The image lies in \([0,N-h)\). The pair arrows give injectivity. If a proper progression appears, its preimages are three distinct old points with
\[
 R=h(\sigma(x)+\sigma(z)-2\sigma(y)).
\]
The right side cannot be zero since \(A\) is a cap. For \(R=h\) a labelled endpoint would point to an unlabelled middle; for \(R=2h\) both endpoints are labelled and either arrow suffices. The negative cases reverse the implication. Hence the image is a cap of size \(|A|-|S|\), forcing \(|S|\ge D\). The finite vertex version of Menger's theorem gives the paths. They involve specified near-progressions of the original cap. The paths can traverse distant sites in a single step.

## An exterior repair test, including prime rearrangements

**PROVED ON PAPER.** Set \(I=[c,c+b)\subset[0,N)\). If one can place all but \(e\) points of \(A\setminus I\) injectively into a progression-free set in \([0,N-h)\), then
\[
             |A\cap I|\ge |A|-r(N-h)-e. \tag{2}
\]
The bound uses only a repair of the exterior. A certificate with \(e\le D-(1+\eta)|A|b/N\) proves a density increment on \(I\). For \(B\) certified starts of equal-width intervals, one may retain at least \(\lceil B/b\rceil\) disjoint intervals: keep the leftmost start and discard the at most \(b-1\) following starts in its interval, then repeat. The retained union covers at least \(B\) sites at the improved density.

One binary repair keeps exterior points left of \(c\) fixed and shifts exterior points at or above \(c+b\) by \(-h\); we use \(h-b\le c\le N-h\), \(b\le h\). Duplicates and remaining progressions can be repaired by deletions. A stronger test allows each exterior point independently to stay or move by \(-h\). For prime \(h=p\), an even stronger test allows an arbitrary affine permutation of the residues modulo \(p\), followed by unrestricted independent placement in \([0,N-p)\) within each assigned residue class. For a given shorter cap \(C\) and affine permutation \(g\), the exact number placeable is
\[
      \sum_{v\bmod p}\min\bigl(|(A\setminus I)_v|,\ |C_{g(v)}|\bigr),
\]
where subscripts indicate residue fibres. Every fibre contributes an elementary bipartite matching. This gives an explicit verification of positive certificates and a finite exhaustive test for their absence.

**COMPUTED.** Consider the size-11 exact maximum
\[
 A=\{0,2,3,7,8,10,15,19,21,24,26\}\subset[0,28).
\]
Take every prime \(p\in[28/4,28/2]\), width \(b=\lfloor p/2\rfloor\) and relative gain \(5/4\). None of the allowed starts can be certified by (2) with an affine permutation and arbitrary fibre placements. Each prime has genuine increments. In every row \(D\ge\lceil5|A|b/(4N)\rceil\), so even with this numerical feasibility condition the repair fails.

| \(p\) | \(b\) | \(r(28-p)\) | Genuine increment windows | Affine-fibre certificates |
|---:|---:|---:|---:|---:|
| 7 | 3 | 9 | 4 of 18 | 0 |
| 11 | 5 | 8 | 2 of 12 | 0 |
| 13 | 6 | 8 | 1 of 9 | 0 |

**COMPUTED.** The same method succeeds on another exact maximum. At \(N=19,\ A=\{2,3,5,6,11,12,14,15\},\ p=7,\ b=3\), binary shifts certify none, unrestricted placement in the original residues certifies two, and arbitrary affine residue permutations certify all five genuine increments among nine starts. The entire check also covers 809 exact maxima, 8,070 directed cut bounds and 44,118 two-sided buffer tests. These are finite examples; (1) supplies the asymptotic limitation on the length of any ordinary progression where density can increase. [Exact verifier](../work/phase34_binary_compression.py) · [Run transcript](../work/phase34_binary_compression.log)
