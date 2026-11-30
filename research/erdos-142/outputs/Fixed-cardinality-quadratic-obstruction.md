# An exact cardinality does not restore the quadratic upper-bound method

**PROVED ON PAPER.** Let \(p\ge 10^{40}\) be prime, \(k=\lfloor p/10^{12}\rfloor\), and \(u=k/p\). There is an affine-invariant real linear functional on Boolean polynomials of degree at most four in \((X_i)_{i\in\mathbb F_p}\) satisfying

\[
L(1)=1,\quad L(X_i)=u,\quad
L(P^2)\ge0\quad(\deg P\le2),\qquad
L((\textstyle\sum_iX_i-k)Q)=0\quad(\deg Q\le3).
\]

Every moment containing a proper modular three-term progression is zero. All moments are rational, and all restrictions to four sites are genuine probability distributions on progression-free patterns. Consequently a degree-four Boolean sum-of-squares refutation using the progression equations and *all* the permitted exact-cardinality equations cannot rule out this fixed positive proportion as \(p\) grows. The same obstruction applies to integer intervals of prime length by assigning the residues their ordinary representatives. It is an obstruction to a proof method, not a construction of actual sets of this density.

For the earlier fixed-cardinality sum-of-squares approach to prime cyclic groups, see [Erik Sjöland, arXiv:1408.1063](https://arxiv.org/abs/1408.1063). The equations and degree used in the certificate here are specified above.

## Enforcing the cardinality equations

**PROVED ON PAPER.** Start from the [signed Fourier construction](Constant-density-quadratic-primal.md) with its density parameter set to \(u\), and write \(y^0_S\) for its moments. Its proof works verbatim for \(0<u\le10^{-4}\). In particular \(y^0_1=u\), \(y^0_2=u^2\), and every legal triple has moment \(u^3\). A set is legal when it contains no proper progression.

Keep the empty and singleton moments and set the pair and legal triple moments to

\[
v=\frac{k(k-1)}{p(p-1)},\qquad w=\frac{(k-2)v}{p-5}.
\]

These enforce the cardinality equation through two conditioned sites: each pair has exactly three forbidden completions distinct from its endpoints. Direct subtraction gives \(|v-u^2|\le2u/p\) and \(|w-u^3|\le8u^2/p\). In the latter bound use \((k-2)/(p-5)\le2u\) and \(|(k-2)/(p-5)-u|\le4/p\).

For each legal triple \(T\) define the residual
\[
r(T)=(k-3)w-\sum_{x\notin T}y^0_{T\cup\{x\}}.
\]
At most nine choices make the quartet illegal. For a legal quartet the moment is \(u^4\) except where some Fourier term with nonzero frequency on \(x\) survives. There are at most \(4\cdot5^3=500\) such choices: choose the frequencies on all four sites and the nonzero frequency determines \(x\) uniquely. The four factors have absolute value at most four. Hence
\[
\|r\|_\infty\le 11u^3+509\cdot257u^4\le12u^3.
\]
Here \(|(k-3)w-(p-3)u^4|\le 11u^3\) uses \(k=pu\).

We will adjust each legal quartet by \(h(S)=\sum_{T\subset S,|T|=3}g(T)\), keeping illegal quartet moments zero. A right inverse gives the needed \(g\) with \(\|g\|_\infty\le 1152u^3/p\).

For the inverse on the complete family, extend a residual by zero to illegal triples. For a \(j\)-subset \(U\) let \(f_j(U)=\sum_{T\supseteq U,|T|=3}r(T)\), and define \(G_j(V)=\sum_{U\subseteq V,|U|=j}f_j(U)\). The operator \(D\) sums a quartet function over the fourth point to get a triple function. Counting the possible added point shows
\[
D G_j=(p-3-j)G_j+(4-j)G_{j-1},\qquad G_{-1}=0.
\]
Set \(a_3=1/(p-6)\), \(a_2=-a_3/(p-5)\), \(a_1=-2a_2/(p-4)\), \(a_0=-3a_1/(p-3)\). Then \(D\sum a_jG_j=r\). To express the quartet function as a sum over its four triples, set \(g(T)=\sum_{j=0}^3 a_jG_j(T)/(4-j)\). For \(p\ge16\), the bounds on \(|a_j|\) for \(j=0,1,2,3\) are \(96/p^4,16/p^3,4/p^2,2/p\), respectively. Using \(\|f_j\|\le p^{3-j}\|r\|\) gives \(\|g\|\le(24+16+6+2)\|r\|/p\).

On legal triples, omitting illegal quartet completions now leaves a residual of norm at most \(9\cdot4\cdot48\|r\|/p\). This is less than half the starting norm. Repeat the same construction on the residual and sum the convergent series. The final triple weights have norm at most \(96\|r\|/p\). The residual operator has rational coefficients and norm less than one, so its geometric series equals the inverse of a finite rational matrix and has rational coefficients. Every operation commutes with affine relabelling. The resulting moments enforce the cardinality identity on every squarefree triple; on an illegal triple all terms are zero. Boolean reduction extends the identities to all polynomials of degree at most three.

## Keeping all quadratic squares nonnegative

**PROVED ON PAPER.** Write \(T_0=\sum_i X_i\). On the fixed slice one can use a representative
\[
P=c+\sum_i a_iX_i+\sum_{i<j}b_{ij}X_iX_j,\qquad
\sum_i a_i=0,\qquad \sum_{j\ne i}b_{ij}=0\text{ for every }i,
\]
where \(b_{ji}=b_{ij}\). Subtract \(\sum_i\lambda_i X_i(T_0-k)\) to center the pair rows: the change in the row-sum vector is \(((p-2)I+\mathbf1\mathbf1^\mathsf T)\lambda\), which is invertible. Then use a constant multiple of \(T_0-k\) to center the linear coefficients. These operations preserve \(L(P^2)\) by the cardinality equations just proved. In this representation the constant is orthogonal to all remaining terms under both the old and new moments. Below write \(A^2=\sum_i a_i^2\), \(B^2=\sum_{i<j}b_{ij}^2\).

The signed Fourier proof retains the positive term \((u-7u^2/2)A^2\): the pair row sums vanish, so the constant part of its derivative at each site is exactly \(a_i\). Its lower estimate for the starting functional is therefore
\[
 L^0(P^2)\ge c^2+(u-7u^2/2) A^2+
 u^2(1/4-540u-79872u^2)B^2.
\]

Changing the pair moment costs at most \(|v-u^2|(A^2+B^2)\). The incident linear–pair terms cancel by the pair row sums. For changes of the triple moment, the cross term between \(a_i\) and a disjoint pair has sum zero if all triples are included. Restoring the prohibited triples requires the completion-incidence matrix, with at most \(3(p-1)/2\) nonzero entries per point row and three per pair column. Its Euclidean operator norm is at most \(3\sqrt p\) by Cauchy–Schwarz. Two pairs meeting in a single point have complete adjacency sum \(-2b_{ij}\) in row \(ij\); at most six neighbours of that row form prohibited triples. Thus changing all legal triple moments costs at most
\[
 |w-u^3|\left[3\sqrt p\,(A^2+B^2)+8B^2\right].
\]

For the quartet adjustment first include all quartets, with the same function \(g\). The change in the quadratic form of disjoint pairs is
\[
2\sum_{i<j}b_{ij}\sum_{s\notin\{i,j\}}g(\{i,j,s\})
                         \sum_{l\notin\{i,j,s\}}b_{sl}.
\]
The inner sum is \(-b_{si}-b_{sj}\). Each pair has \(2(p-2)\) neighbours sharing one site, so \(2|xy|\le x^2+y^2\) bounds the displayed absolute value by \(4p\|g\|B^2\). Each fixed pair belongs to at most \(6p\) illegal quartets: a progression either contains the entire pair (three completions and at most \(p\) further sites), or it contains just one endpoint (at most \(3(p-1)/2\) progressions for each choice of endpoint). Deleting those quartet corrections costs at most \(24p\|g\|B^2\) by the symmetric absolute row-sum bound. The total quartet cost is at most \(32256u^3B^2\).

Since \(10^{-12}/2\le u\le10^{-12}\) and \(p\ge10^{40}\), all three changes together cost less than \(u^2(A^2+B^2)/100\). The original lower estimate therefore implies positivity for every quadratic polynomial. The legal quartet change is at most \(4608u^3/p\), less than half of \(u^4\). Legal moments of sizes up to four lie between \(u^{|S|}/2\) and \(257u^{|S|}\). Inclusion–exclusion now gives positive atom mass for each legal pattern on any four sites, since \(257((1+u)^4-1)<1/2\); illegal patterns have zero mass.

**COMPUTED.** The [exact referee](../work/phase12_fixed_card.py) checks the full inclusion right inverse, the illegal-completion error on sample primes, the cancellation for zero-row-sum coefficients, and rational constant bounds used above. The argument for all primes above the threshold is a paper proof.

**COMPUTED.** A [separate orbit-based solver](../work/phase12_primal_fixed_slice_verify.py) verifies the full cardinality identities at \((p,k)=(37,6),(61,8),(101,10)\). A [second independent referee](../work/phase12_blocks_fixed_audit.py) with arguments `101 6` verifies those identities, the complete quadratic Gram positivity condition and every four-site probability for that sample. Four-site positivity can fail at other small parameters. Those computations exercise the construction outside the asymptotic range of the theorem.
