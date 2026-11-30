# Two reflected holes at a fixed spacing and a control for small moduli

Let \(A\) be a nonempty finite set of integers containing no proper three-term arithmetic progression. Write \(r_S(d)=|\{x:x,x-d\in S\}|\) and \(C_b=\{x\in A:2x-b\in A\}\). A hole means an integer outside \(A\). It can be outside the interval spanned by \(A\).

## Exact exceptions when a reflected point returns

**PROVED ON PAPER.** Fix \(d\ne0\). Pair two centers \(x,x-d\in C_b\), allowing every integer \(b\). There are exactly \(r_A(d)r_A(2d)\) such choices of \((b,x)\). Define \(Q(d)=|\{a:a,a+d,a+3d\in A\}|\). The exact number for which **all three** points \(b-2d,b,b+2d\) are holes is

\[
 r_A(d)r_A(2d)-Q(d)-Q(-d).
\]

When both pair counts are positive, the proportion giving three holes is at least \(1-2/\max(r_A(d),r_A(2d))\). These are counts with multiplicity: different pairs can produce the same three holes.

**Proof.** Choose independently \(x,x-d\in A\) and \(y,y-2d\in A\), then set \(b=2x-y\). This is a bijection. If \(b\in A\), the progression \(b,x,2x-b\) forces \(x=b\); the other center similarly forces \(x-d=b\), impossible. If \(b+2d\in A\), the points \(2(x-d)-b,x,b+2d\) form a progression. Hence \(x=b+2d\). This exceptional pair exists precisely when \(b+d,b+2d,b+4d\in A\), and is then unique. Replacing \(d\) by \(-d\) gives the other exception. Both cannot occur at the same \(b\), since \(b-2d,b+d,b+4d\) would be a proper progression. Finally, \(Q(d)\) is at most each pair count by using the first two or last two sites of its defining triple. The same applies to \(Q(-d)\).

**LEAN-CHECKED.** Lean 4.33.1 verified the characterization of an exceptional positive return and the exclusion of simultaneous returns. The count above uses the displayed bijection. [Lean source](ReflectedReturns.lean) · [Axiom report](../work/phase47_returns_lean.log)

## Exact balance at every prescribed small modulus

**PROVED ON PAPER.** For each fixed cutoff \(Q\ge2\) and every nonempty cap \(S\subset[0,N)\) of size \(h\), there is an integer cap \(A\) in an interval of length \(O_Q(N)\), with density at least \(c_Qh/N\), for which all of the following hold.

- There are at least \(c_Q(h/N)|A|^2\) ordered shift-one rows \(a+r-2c=1\).
- \(A\) has exactly the same number of points in each residue class modulo \(q\), simultaneously for every \(2\le q\le Q\). The ambient interval can have length a multiple of every such \(q\), so restricting to an entire residue class gives exactly zero density gain.
- There is a prime \(p>Q\) such that all these unit rows have distinct endpoint residues 0 and 9 and middle residue 4 modulo \(p\). Every reflected hole from two of these rows with a common anchor lies in the empty residue \(-1\) or 8 modulo \(p\), according to which endpoint is used as anchor.

**Construction.** Set \(M=\operatorname{lcm}(1,\ldots,Q)\) and choose a prime \(p>\max(19,Q)\). Let \(s\) maximize the number \(E_S\) of triples in \(S^3\) with defect \(x+z-2y=s\). As in the [four-anchor construction](Shared-anchors-and-missing-midpoints.md), use the three low-coordinate sets

\[
 pS,\qquad pS+4,\qquad p(S-s)+9.
\]

Call their union \(A_0\), and let \(D\) be its diameter. Now choose an integer cap \(U\) containing exactly one representative of each residue modulo \(M\). One explicit choice is \(u_i=i+2M i^2\) for \(0\le i<M\). An equality \(u_i+u_k=2u_j\) first forces \(i+k=2j\) by reduction modulo \(2M\), then \(i^2+k^2=2j^2\), hence \(i=j=k\). Choose \(t\) maximizing the defect count \(E_U\) in \(U^3\). Choose \(k>2D+1\) divisible by \(p\) and coprime to \(M\), for example the first eligible number of the form \(p(1+M j)\) for nonnegative \(j\).

Above each \(a\in A_0\), put the points \(a+ku\), using \(u\in U\) above tags 0 and 4 and \(u\in U-t\) above tag 9. All representations are unique because \(k>D\). Any zero or unit defect forces the high-coordinate defect to vanish and the low-coordinate defect to equal the target, since low defects have absolute value at most \(2D\). For zero, the low points then coincide since \(A_0\) is a cap, and the high-coordinate cap in that fiber forces all three points to coincide. For one, the tags force precisely the designated middle and endpoints. Exactly \(2 E_S E_U\) ordered rows survive. Each low site separately supplies all residues modulo \(M\) exactly once. All centers have residue 4 modulo \(p\), so reflecting an endpoint of tag 9 or 0 about any of them gives a point of tag \(-1\) or 8. Both are absent.

There are \(3hM\) sites, \(E_S\ge h^3/(4N-3)\) and \(E_U\ge M\) from the diagonal at shift zero. For fixed \(Q\), the chosen \(k\) is \(O_Q(N)\) and the high fibers have bounded diameter and relative displacement depending only on \(Q\). Pad the ambient interval to a multiple of \(M\) to finish. The claim about empty residues concerns shift one; unrestricted maximizing shifts need not equal one.

**PROVED ON PAPER.** Even a slowly growing collection of moduli can miss this example at the Behrend scale. If \(Q\log(2Q)=o(\sqrt{\log N})\), then \(M\le Q^Q\) has \(\log M=o(\sqrt{\log N})\). Choose \(p=O(Q+20)\) by Bertrand's postulate. For large \(N\) we have \(M\le N\), \(k=O(pN)\), and the construction fits inside an interval of length \(O(pNM^3)\) after padding, since \(\operatorname{diam}U=O(M^3)\). Its density is at least a constant times \(h/(NpM^2)\), and its ordered unit count divided by \(|A|^2\) is at least a constant times \(h/(NM)\). Both costs relative to \(h/N\) are \(\exp[o(\sqrt{\log N})]\). This preserves any input leading coefficient on that scale.

**IDEA.** These statements test different aspects of the proposed Roth argument. Frequent spacings give simultaneous holes with an exact error count. Testing a bounded list of moduli can still overlook where the holes concentrate. The example also has a genuine density increment at its hidden modulus: its three occupied classes each contain one third of the set. Turning either observation into a density increment for arbitrary caps remains open.

**COMPUTED.** [Independent finite checker](../work/phase47_hole_checks.py) · [Transcript](../work/phase47_hole_checks.log)
