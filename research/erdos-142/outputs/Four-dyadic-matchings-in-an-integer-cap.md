# Four dyadic matchings in an integer cap

**PROVED ON PAPER with a COMPUTED finite certificate.** Let \(A\) be a finite set of integers without any nonconstant three-term arithmetic progression. Put \(C_A(s)=|\{x\in A:x+s\in A\}|\). For every nonzero integer \(d\),

\[
C_A(d)+2C_A(2d)+2C_A(4d)+C_A(8d)\ \le\ \frac{15}{8}|A|.
\]

The coefficient \(15/8\) is sharp. In particular some one of these four overlaps is at most \(5|A|/16\). Sharpness here refers to the displayed weighted sum. [Exact Python certificate](../work/phase50_dyadic_matching.py)

## The finite certificate

**PROVED ON PAPER.** Since \(C_A(s)=C_A(-s)\), take \(d>0\). Split \(A\) by residue modulo \(d\) and divide each class by \(d\) after translation. Both sides add over classes, so it suffices to prove the \(d=1\) case.

List the sites in increasing order. A state records offsets \(0,\ldots,23\) from the most recent site, with a bit set at each occupied offset. To append a site at a positive gap \(g\), shift the old offsets by \(g\). Reject the transition if offsets \(s\) and \(2s\) are both occupied for some \(1\le s\le12\), since the new site completes a progression. Otherwise give the transition weight \(w\) equal to the sum of \(1,2,2,1\) over the occupied offsets \(1,2,4,8\). Discard offsets at least 24, and set bit zero. Offset 24 is available for the progression test before it is discarded. All gaps \(g\ge25\) give the same transition to the singleton state with weight zero.

**COMPUTED.** Beginning with the singleton, there are 30,352 reachable states. The verifier constructs an integer function \(P\) and checks

\[
8w-15\ \le\ P(\text{target})-P(\text{source})
\]

on all 612,918 allowed state-gap pairs for \(1\le g\le25\). To reconstruct \(P\), start every value at zero. In a synchronous round, raise each target to the maximum of its current value and all incoming candidates \(P(\text{source})+8w-15\). Exactly 17 rounds change values. The largest final value is 19. The final verification tests each allowed gap, including gaps merged during the construction. Replay with Python 3 using `python work/phase50_dyadic_matching.py`. [Verifier](../work/phase50_dyadic_matching.py)

**PROVED ON PAPER.** There is no endpoint error. For a nonempty finite cap, start at the singleton representing its first point. Append all remaining sites, then append one extra site at gap 25. This closes a walk back to the singleton, with exactly \(|A|\) transitions. Its weights sum to the four weighted overlaps because every pair contributes when its larger endpoint is appended and the closing transition has weight zero. Summing the certificate around the walk gives the theorem. The empty cap satisfies it directly.

## Equality at every size scale

**PROVED ON PAPER, COMPUTED for the finite witness.** The cap

\[
U=\{0,2,6,8,9,11,15,17\}
\]

has overlaps \(1,4,2,2\) at \(1,2,4,8\), respectively. Its weighted sum is 15. For any finite integer cap \(S\), the set \(43S+U\) is a cap and attains the same ratio. Indeed a zero second difference reduces modulo 43 to a zero second difference in \(U\), since the low-coordinate defect has absolute value at most 34. All three low coordinates then coincide, and the same follows in \(S\). Distinct blocks have separation at least \(43-17>8\), so all four overlap counts multiply by \(|S|\). The certificate also checks the resulting 32-point cap with \(S=\{0,1,3,4\}\).

## Consequences for the reflected fibers

**PROVED ON PAPER.** Define \(C_b=\{x\in A:2x-b\in A\}\), \(W(b)=|C_b|\), and \(W_s(b)=C_{C_b}(s)\). Every \(C_b\) is itself a cap. Thus the four-term bound holds for these matchings pointwise in \(b\), with right side \(15W(b)/8\). For the total matching mass one obtains

\[
\frac13\sum_{i=0}^2\sum_b W_{2^i d}(b)\ \le\ \frac{15}{128}|A|^2.
\]

To see this, summing \(W_s(b)\) over \(b\) gives \(C_A(s)C_A(2s)\). Choose independently pairs \(x,x+s\) and \(y,y+2s\) in \(A\), then put \(b=2x-y\). Also \(C_A(s)+C_A(2s)\le3|A|/4\). Here is a short direct proof. Each distance gives a matching, so its incident vertices number twice its overlap. At a vertex incident to both distances, the two neighbors lie on opposite sides, since the other choice gives three equally spaced sites. This determines an endpoint pair at distance \(3s\), and at most one of the two internal sites can be occupied. Hence

\[
2C_A(s)+2C_A(2s)-|A|\le C_A(3s)\le |A|/2 .
\]

By the arithmetic-geometric mean inequality the product \(C_A(s)C_A(2s)\) is consequently at most \((3|A|/16)(C_A(s)+C_A(2s))\). Sum over \(s=d,2d,4d\) and apply the sharp four-spacing bound. These estimates exclude simultaneous large overlaps. The equality construction permits any cap in its high coordinate, so the weighted extremal statistic alone leaves its larger-scale density unrestricted.
