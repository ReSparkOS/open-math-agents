# Unit second differences can live in one narrow band and still force short equal slopes

For a sequence \(f(0),\ldots,f(m-1)\) write \(D_df(j)=f(j-d)+f(j+d)-2f(j)\) for \(d>0\) with both endpoints in range. A unit row is an index progression with \(D_df(j)=1\). Let \(K_{\mathbb R}(m)\) and \(K_{\mathbb Z}(m)\) be the maximum number of unit rows on real and integer sequences respectively with no zero second differences on proper index progressions. [Connection to the unrestricted upper bound](Unit-second-differences-on-an-integer-graph.md)

## Exact separation, including every unintended row

**PROVED ON PAPER.** Fix an admissible real sequence and its **entire** unit-row mask. Given integers \(q\ge1\), \(M>q(m-1)\) and \(H\ge1\), there is an integer sequence \(F\) on \(0,\ldots,2M+q(m-1)\) with the following properties.

* Each original unit row \((j,d)\) gives exactly two new unit rows. Their common center is \(M+qj\), and their spacings are \(M-qd\) and \(M+qd\). These are all the unit rows of \(F\).
* Every other proper second difference has absolute value strictly greater than \(H\). No site that is the center of one unit row is an endpoint of any unit row.
* One may require the entire set of height values to be injective and free of ordinary three-term progressions.

In particular \(K_{\mathbb Z}(m)\le K_{\mathbb R}(m)\) and \(K_{\mathbb Z}(3m)\ge 2K_{\mathbb R}(m)\). A bound on the integer problem transfers to real labels up to these absolute constants. Integrality can exclude particular masks at their original length, as the [radius-two example](Residue-tests-for-unit-second-differences.md) shows.

**Proof.** The true unit equations form an affine linear system over the rationals, with right side one. Its rational solutions are dense in its real solution space by Gaussian elimination. Choose one close enough to the original values to preserve every tested inequality \(D\ne0\), and also \(D\ne1\) on the unmarked rows. Clear denominators to get integer values \(a_i\) with a positive target \(L\). Add a sufficiently large common linear shear \(Ci\) so that all \(a_i\) are distinct and form an ordinary integer cap. Such a shear preserves every index second difference, and unequal index gaps cannot give a new height midpoint equality for large \(C\).

Use the roles \(b=0,1,2\), putting site \(i\) of role \(b\) at index \(bM+qi\). Write \(t>H+3\) and \(B>4t+H+10\) for integers. Assign the height

\[
 B\big(a_i-L\,1_{\{b=2\}}\big)+t b+1_{\{b=2\}}.
\]

For any triple of these heights a residual of magnitude at most \(H\) requires the multiple of \(B\) to vanish. The remaining tags either all coincide, giving zero, or their middle is role 1 and their endpoints are roles 0 and 2, giving one. The constant-role zero case is impossible on distinct sites because each role is a cap. Height values across roles are distinct by their residues. In the transversal case the index condition is precisely \(i+k=2j\); the height condition becomes \(a_i+a_k-2a_j=L\). When \(i=k=j\) the latter fails. Swapping \(i,k\) gives the two stated spacings. Fill every unused site with a new integer, avoiding small residuals for every triple of distinct assigned heights including the new one. At each step only finitely many values are excluded. This provides the claimed cap and does not introduce a unit row. The special choice \(q=1,M=m\) gives the comparison at length \(3m\).

**LEAN-CHECKED.** The integer tag implication, including the absolute-value bound and both alternatives, was checked in Lean 4.33.1 with the three standard axioms. The full construction and its transfer between real and integer sequences are proved on paper. [Lean source](IsolatedUnitCurvature.lean) · [Axiom report](../work/phase45_isolation_lean.log)

**PROVED ON PAPER.** For any fixed \(\varepsilon>0\), take \(M\ge qm/\varepsilon\). All successful spacings are congruent to \(M\bmod q\) and lie in \([M(1-\varepsilon),M(1+\varepsilon)]\). Thus a proof requiring unit rows at both \(d\) and \(2d\) somewhere, or a chain in which a successful endpoint is another successful center, cannot be necessary for high unit count up to constant rescaling of length. Even \(q\) and \(M/(qm)\) can grow as \(\exp[o((\log m)^a)]\) without affecting the leading density loss on the \((\log m)^a\) scale for fixed \(0<a\le1\): choose \(M\) of this order, use the exact doubled count, and compare the two squared lengths. The parameter \(H\) has no length cost.

## What still propagates to short spacings

**PROVED ON PAPER.** Take **any** integer sequence of length \(m\) with \(E=\rho m^2>0\) unit rows, even if some other rows have zero curvature. Let

\[
 R_g(u)=\#\{i:0\le i<i+g<m,\ f(i+g)-f(i)=u\}.
\]

Choose any positive integers \(s,L\) with \(sL\le m\) and \(L\ge4/\rho\). For at least \(\rho^2 L/16\) distinct multipliers \(1\le h<L\), there is an integer \(u\), possibly zero, such that

\[
 R_{hs}(u)\ \ge\ \rho^2 m/32,\qquad
 R_{2hs}(2u)\ \ge\ \rho^2 m/32.
\]

Equivalently the same slope occurs on many short chords of length \(hs\) and on many of twice that length. The assertion applies to every choice of base step \(s\) in range. The two collections can occupy different blocks of the sequence.

For the proof, fix the left endpoint \(a\) of a unit row, and divide the possible centers \(j\) by residue modulo \(s\), then into consecutive runs of at most \(L\) sites within that residue. There are at most \(m/L+s\le2m/L\) buckets per anchor. Let \(P\) count distinct unordered pairs of successful centers sharing an anchor and bucket. By Cauchy–Schwarz on at most \(2m^2/L\) anchor-buckets,

\[
 P\ge \frac{E^2 L}{4m^2}-\frac E2\ge\rho^2 m^2L/8 .
\]

If the two centers are \(j,j+hs\), subtract their unit equations. With right endpoints \(b=2j-a,\ b+2hs\), this gives \(f(b+2hs)-f(b)=2(f(j+hs)-f(j))\). The pair of starting sites \(j,b\) recovers the anchor \(a=2j-b\). Therefore

\[
  P\le\sum_{1\le h<L}\sum_u R_{hs}(u)R_{2hs}(2u).
\]

Each inner sum is at most \(m^2\). At least \(\rho^2L/16\) multipliers have inner sum at least \(\rho^2m^2/16\). For any such multiplier, if no common \(u\) attained both displayed multiplicities, splitting into the terms with small first multiplicity and the remaining terms would give a total below \(\rho^2m^2/16\), using \(\sum_u R_g(u)\le m\). This proves the claim.

**IDEA.** Test what the short equal slopes force jointly when \(s\) varies. In a zero-free sequence the two occurrences \((i,i+g)\), \((i+g,i+2g)\) of the same displacement \((g,u)\) cannot be adjacent. The counting lemma gives many occurrences but supplies no alignment of their starting indices. A bound on this alignment across a growing set of steps is still missing, even for an intermediate positive logarithmic exponent.

## A structured subset in a short index progression at every scale

**PROVED ON PAPER.** For every \(s,L\) with \(sL\le m\) and \(L\ge8/\rho\), some index progression of step \(s\) and at most \(2L\) sites has graph \(P=\{(i,f(i)):i\text{ in the progression}\}\) of additive energy

\[
 {\cal E}(P)=\#\{(a,b,c,d)\in P^4:a-b=c-d\}\ \ge\ \rho^2 L^3/48 .
\]

Consequently there is \(P'\subseteq P\), of size at least \(c\rho L\), with \(|P'-P'|\le C\rho^{-8}|P'|\) for absolute \(c,C>0\). The horizontal projection of \(P'\) thus occupies at least a constant times \(\rho\) of a short progression, and the point differences take comparatively few values. When \(f\) has no zero second differences, \(P'\) itself is progression-free in the integer plane.

To see the energy bound, use the same buckets \(B\) of at most \(L\) consecutive center indices in each residue class modulo \(s\). Also partition the right endpoints into buckets \(C\) of at most \(2L\) sites per residue modulo \(s\). For a fixed anchor \(a\) and \(B\), the possible right endpoints \(2j-a\) share a residue modulo \(s\) and span at most \(2L-1\) consecutive ranks in it. Thus at most two \(C\)'s occur. At most \(4m^2/L\) triples \((a,B,C)\) are occupied. Pairing distinct successful rows in a common triple gives at least \(E^2L/(8m^2)-E/2\ge\rho^2m^2L/16\) pairs. There are at most \((m/L+s)(m/(2L)+s)\le3m^2/L^2\) pairs of buckets, so some \(B,C\) account for at least \(\rho^2L^3/48\) paired rows.

Write \(G_B,G_C\) for their graphs. For the two successful centers \(j<j'\) with corresponding right endpoints \(b,b'\), the vector difference of the two right endpoints on the graph is twice the vector difference of the centers. Conversely, specifying the ordered pairs of full graph sites recovers the anchor from \(2j-b\). The paired rows thus inject into the quadruples counted by \(\sum_v r_{G_B-G_B}(v)r_{G_C-G_C}(2v)\), where \(r\) counts ordered representations. This sum is at most \(\sqrt{{\cal E}(G_B){\cal E}(G_C)}\) by Cauchy–Schwarz, since multiplication by two is injective. This proves the first assertion.

For the last assertion apply the quantitative Balog–Szemerédi–Gowers theorem of Reiher and Schoen with a fixed \(\epsilon=1/4\). Here \(K_0=|P|^3/{\cal E}(P)\le384/\rho^2\). The size guaranteed is at least \((3/4)\sqrt{{\cal E}(P)/|P|}\ge(3/(4\sqrt{96}))\,\rho L\), and the difference ratio is \(O(K_0^4)\). This last step uses their theorem; the preceding localization and energy estimate were direct counts. [Reiher and Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*](https://arxiv.org/abs/2308.10245)

**PROVED ON PAPER, with exact finite checks.** Here is a zero-free example distinguishing genuine short chords from short unit rows. Put \(n=2^r,\ M=4n\), and encode the binary digits of \(i<n\) as ternary digits of \(a_i\in\mathbb Z\). The set of \(a_i\)'s is a cap by digitwise comparison of a midpoint equation. Place \(2B a_i\) at index \(2i\), \(B a_i+t\) at \(M+i\), and \(2B a_i+2t+1\) at \(2M+2i\), with the tags and safe filling as above. The length may be padded to \(10n\). Every unit row comes from endpoint indices \(i,j\) with disjoint binary supports and output index \(k=i+j\); conversely every such ordered pair gives a different unit row. Indeed the required physical equation is \(a_i+a_j=a_k\), in which no ternary carry is possible. Thus there are exactly \(3^r\) units, all at spacings \(M+j-i\) between \(3n\) and \(5n\).

At each \(g=2^\ell<n\), the middle block already has at least \(n/2\) occurrences of the chord \((g,B3^\ell)\): start at a number whose \(\ell\)-th bit is zero. The right block likewise gives at least \(n/2\) occurrences of \((2g,2B3^\ell)\). There is no unit at any of those short spacings. At \(r=18\) the exact size formula gives \(L=\lceil8/\rho\rceil\) with \(2L<3n\), so the positive localization theorem applies wholly below the band of unit spacings. The checker enumerates pairs through six bits and evaluates the closed formulas at eighteen.

**COMPUTED.** The referee checks whole output masks, height gaps, and the equal-slope counting inequalities on independent examples. [Checker](../work/phase45_isolated_band.py) · [Transcript](../work/phase45_isolated_band.log)
