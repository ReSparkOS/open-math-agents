# Large lift fractions require unequal bin occupancies

**PROVED ON PAPER.** Consider three distinct bins in arithmetic progression in a translated integer quotient of a progression-free set. Let \(a\le b\le c\) be their occupancies in size order, \(H=ab\), and \(L\) the number of physical rows \(x+z=2y+1\) with \(x,y,z\) in the three bins in spatial order. Then
\[
                L\le c\left[1+2a\left(1-\frac{L}{H}\right)\right].       \tag{1}
\]
In particular, \(L=H\) requires \(c\ge ab\). If \(a=b=c=s\), then \(L/H\le (2s+1)/(3s)\). This restricts the number of rounded rows that actually lift over one quotient progression, beyond the bound \(H\) obtained by specifying any two sites.

### A missing crossing for every collision

Choose the largest fibre as a label set \(T\), irrespective of its position in the progression. The other two fibres form sides \(U,V\) of sizes \(a,b\). In local bin coordinates each pair has a unique candidate label \(\ell(u,v)\), an affine function with both slopes nonzero; a half-integral candidate is permitted and does not give an edge. Draw an edge precisely when the candidate lies in \(T\). The graph has \(L\) edges, and edges with a given label form a matching. Suppose two distinct edges \((u,v)\), \((u',v')\) have the same label \(s\). The two crossed labels have sum \(2s\), and neither equals \(s\). At least one crossed edge is missing because \(T\) is progression-free. This proof works whenever the three starting sets are caps, even in the absence of the separate zero-row condition.

If \(m_s\) is the size of the matching with label \(s\) and \(d(u),d(v)\) are degrees, it follows that
\[
 \frac12(L^2/c-L)\le\sum_{s\in T}\binom{m_s}{2}
 \le\sum_{(u,v)\ {\rm missing}}\min(d(u),d(v))
 \le aL(1-L/H).
\]
The middle inequality holds since pairs of edges that use a given missing crossing and a given label are unique. For the last inequality, sum \(d(v)(a-d(v))\) over the size-\(b\) side and apply Cauchy–Schwarz. This proves (1), including the empty-edge case.

The absence of physical zero-defect rows gives another exact test. Now let \(X,Z\) denote the spatial endpoint fibres and let \(Y\) be the middle fibre, using their residues within each bin. Put \(S=X+Z\) and let \(r(s)\) count its representations. Then \(2Y\cap S=\varnothing\), and
\[
 L=\sum_{\substack{y\in Y\\ 2y+1\in S,\ 2y\notin S}}r(2y+1).
\]
Thus, at fixed endpoints and a budget \(|Y|\le h\), the largest possible \(L\) over all cap middles with no zero row is a finite weighted independent-set problem: select a progression-free subset of at most \(h\) local indices \(y\) with \(2y+1\in S\), \(2y\notin S\), using weights \(r(2y+1)\). This is an equality for the single fibre triple.

### An inequality across all occupied bin triples

For each proper increasing arithmetic progression \(\tau\) of occupied bins, use the preceding notation \(a_\tau,b_\tau,c_\tau,H_\tau,L_\tau\), and let \(H=\sum_\tau H_\tau,\ L=\sum_\tau L_\tau\). Equation (1) and \(L_\tau\le H_\tau\) imply
\[
 L_\tau^2\le a_\tau c_\tau\,[\,b_\tau+2(H_\tau-L_\tau)\,].
\]
Consequently
\[
          L^2\le \left(\sum_\tau a_\tau c_\tau\right)
                \left(\sum_\tau b_\tau+2(H-L)\right),\qquad
          \sum_\tau a_\tau c_\tau\le 3n^2/2,                          \tag{2}
\]
where \(n\) is the total number of original points. For the second bound charge the smallest and largest bin in each triple, breaking ties in a fixed way. Two distinct prescribed bin indices occur together in at most three proper progressions. The sum of their occupancy products over all unordered pairs is at most \(n^2/2\). The first bound in (2) also holds if the two factors on the right and \(L\) on the left are replaced by their expectations under any common law of quotients: apply Cauchy–Schwarz jointly over quotients and triples. One may retain only a specified subset of triples in this argument.

**A consequence at each scale.** Suppose \(A\subset[0,N)\) is a cap with \(n\) elements and \(W(A)\ge\alpha n^2\), counting unordered opposite-parity pairs whose lower rounded midpoint is in \(A\). Take the width law \(B=M/j\), \(1\le j\le m\), with \(M\) a multiple of \(1,\ldots,m\) and a uniform offset. The probability of \(j\) is \((m+1-j)/\binom{m+1}{2}\). Write \(\kappa=\kappa_m\ge1/3\) for the guaranteed row-survival fraction. [Quotient survival theorem](Rounded-midpoints-in-translated-integer-quotients.md)

Put \(s=\lceil48/(\kappa\alpha)\rceil\). If
\[
  M\le\alpha n,\qquad 3s(mN/M+2)\le\kappa\alpha n/4,
\]
then the actual fraction of pair capacity used satisfies
\[
                   1-\frac{\mathbb E L}{\mathbb E H}\ge\kappa\alpha/96.       \tag{3}
\]
Indeed, at most \(n\lfloor M/2\rfloor\) rounded pairs have endpoint gap below \(M\). The quotient survival theorem gives \(\overline L=\mathbb E L\ge\kappa\alpha n^2/2\). Bins of occupancy below \(s\) contain at most \(s(mN/M+2)\) points in total. All triples involving such a bin have capacity at most \(3ns(mN/M+2)\) in total, by charging a smallest bin and a second-smallest bin and counting their at most three completions. Thus the expected number \(L_*\) of lifts in triples with \(a_\tau\ge s\) is at least \(\overline L/2\). Set \(\overline H=\mathbb E H\) and \(\lambda=\overline L/\overline H\). Applying (2) to these remaining triples gives
\[
  (\overline L/2)^2\le L_*^2\le(3n^2/2)\overline H[1/s+2(1-\lambda)].
\]
Here \(b_\tau=H_\tau/a_\tau\le H_\tau/s\). If \(\lambda\ge1/2\), the bracket is at least \(\lambda\overline L/(6n^2)\ge\kappa\alpha/24\); subtracting \(1/s\le\kappa\alpha/48\) proves (3). If \(\lambda<1/2\), (3) follows directly. When \(N=n^{1+o(1)}\), \(\alpha=n^{-o(1)}\) and \(m\) is fixed, these conditions hold throughout an interval of admissible scales from \(n^{o(1)}\) to \(n^{1-o(1)}\). The defects certified at different scales may be paid by the same pairs. No accumulation of (3) over scales has been proved.

**Adversarial example.** Take caps \(U,V\) supported on disjoint base-four digit positions, with each element a single power of four. The sum \(U+V\) is a cap and has \(|U||V|\) elements. Indeed in any row there are no digit carries; 0/1 digit midpoint identities force equality. Use \(X=2U,\ Z=2V+1,\ Y=U+V\). Every endpoint pair gives a unit-defect row and none gives a zero row. This attains \(L=H\) with \(c=ab\), so equality can occur at precisely the cardinality threshold of (1). It is realized inside an actual integer cap: take bin width \(B\) larger than twice every residue and put \(X,Y,Z\) in bins \(0,3,6\) respectively. Every proper progression among distinct bins must use exactly those three indices in order, since the fine discrepancy has absolute size below \(2B\) and a nonzero coarse discrepancy is a multiple of three. The mixed zero row is excluded by parity.

**COMPUTED.** An exact verifier checked all zero-row-free cap triples through bin width seven, identifying swapped endpoints. It also tested (2) on 6,336 translated quotients of actual caps in \([0,12)\), and verified the unbalanced extremal examples at sizes \(3,3,9\) and \(5,5,25\). [Python verifier](../work/phase41_rank_fibre_deficit.py) · [Run transcript](../work/phase41_rank_fibre_deficit.log)
