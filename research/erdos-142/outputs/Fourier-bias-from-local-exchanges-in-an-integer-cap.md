# Fourier bias forced by local exchanges in a maximum integer cap

Let \(A\subset[0,N)\) have no proper integer three-term progression. Choose an odd prime \(P>2N\) and use ordinary representatives in \(\mathbb F_P\). Put
\[
 \alpha=|A|/N,\qquad f=1_A-\alpha1_{[0,N)},\qquad
 M=\max_{\xi\ne0}\left|\sum_{x\in\mathbb F_P} f(x)e^{2\pi i\xi x/P}\right|,\qquad
 \Delta=r_3(N)-|A|.
\]
For \(R\subset A\), its **released sites** \(H_R\) are the \(x\in[0,N)\setminus A\) for which \((A\setminus R)\cup\{x\}\) is progression-free. They include sites which could be added individually even before the deletion. Set \(r=|R|\), \(t=r+\Delta\), \(h=|H_R|\).

**PROVED ON PAPER.** For \(t\ge1\), every progression-free \(B\subseteq H_R\), of size \(b\), satisfies
\[
 b(1-3\alpha t)\ \le\ t(1+3M). \tag{1}
\]
The entire released set, which can contain progressions, satisfies
\[
 h(1-6\alpha t)\ \le\ 2t^2+6tM. \tag{2}
\]
If \(A\) is an exact maximum and \(r=1\), (1) holds with \(b=h\), without assuming anything about progressions inside \(H_R\). In particular, if \(6\alpha t\le1/2\), then \(M\ge h/(12t)-t/3\). The interval baseline has been subtracted, so a positive lower bound detects a correlation beyond the geometry of the interval. Below we convert it to a density increment on an ordinary progression.

## Why compatible replacements detect a Fourier coefficient

Draw a graph on \(H_R\), joining \(x,y\) when they form an integer progression with a retained point of \(A\setminus R\). A subset of the released sites with no graph edge and no internal progression can be added simultaneously. Its size is at most \(t\) by the definition of \(r_3(N)\). For a progression-free \(B\), only graph edges matter. Its induced graph has independence number at most \(t\), hence at least \(b(b-t)/(2t)\) edges. One proof orders vertices at random and retains the vertices preceding all their neighbors. They form an independent set of expected size \(\sum_v 1/(\deg(v)+1)\ge b^2/(2e+b)\).

For any \(B\subseteq H_R\), write \(e(B)\) for its number of graph edges. Count each pair of new points once for each old site completing it, allowing the old site to range over all of \(A\). With \(a\in A\) and \(x,y\in B\), the count is at most the sum of half the ordered count of \(x+y=2a\) and the ordered count of \(x+a=2y\), both in \(\mathbb F_P\). Each count is at most \(\alpha b^2+M b\). Indeed the term from \(\alpha1_{[0,N)}\) is at most \(\alpha b^2\), since \(x,y\) determine \(a\). Fourier inversion of the remaining \(f\)-term in the first equation yields a contribution bounded by \(P^{-1}M\sum_\xi|\widehat{1_B}(\xi)|^2=Mb\). In the second, use Cauchy–Schwarz on \(\widehat{1_B}(\xi)\widehat{1_B}(-2\xi)\) and invertibility of doubling. Thus
\[
 e(B)\le\tfrac32(\alpha b^2+Mb).
\]
Comparing the bounds gives (1). When \(t=1\), any two distinct sites already form a progression-free set. Every pair must therefore be an edge, proving the strengthened assertion for \(H_R\) itself.

For (2), an increasing list of \(h\) integers has at most \(\lfloor(h-1)^2/4\rfloor\) proper progressions. At its \(j\)-th entry, indexed from zero, there are at most \(\min(j,h-1-j)\) choices of endpoints. If \(h\ge2t\), retain each released site independently with probability \(u=2t/h\). Delete one site from each surviving conflict edge and each surviving internal progression. The remaining set can be added simultaneously, giving
\[
 t\ \ge\ uh-u^2e(H_R)-u^3 h^2/4.
\]
Substitute the Fourier edge estimate to obtain (2). For \(h<2t\), (2) follows from \(2t\le2t^2\).

**PROVED ON PAPER.** Write \(\eta=M/|A|\), \(L=\lfloor\sqrt N\rfloor\), and suppose \(m=\lfloor\eta L/(16\pi)\rfloor\ge1\). There is an ordinary arithmetic progression \(Q\subset[0,N)\) of length at least \(m\) and relative gain
\[
 |A\cap Q|/|Q|\ \ge\ (1+\eta/4)\alpha .
\]
Choose a frequency attaining \(M\). Pigeonholing \(0,\xi/P,\ldots,L\xi/P\) on the unit circle gives \(1\le s\le L\) with \(\|s\xi/P\|\le1/L\). Each residue class mod \(s\) in the interval has length at least \(L\); partition it into progressions of size \(m\) to \(2m\), merging any short final remainder. Since \(M\le\sum|f|\le2|A|\), we have \(m\le L\). Replacing the character by its value at the first point of each block costs at most \((4\pi m/L)\sum|f|\le M/2\) in the Fourier sum. Therefore the sum of the absolute discrepancies \(\big||A\cap Q|-\alpha|Q|\big|\) over blocks is at least \(M/2\). Their signed sum is zero, so their positive part totals at least \(M/4\). Dividing by the total block length \(N\) gives the assertion. This step is the elementary Fourier-to-progression argument; the new hypothesis available to feed it is a sufficiently large release count.

## A pointwise condition on unique completion pairs

**PROVED ON PAPER.** Among the cardinality maximizers, choose \(A\) maximizing \(\sum_{a\in A}a\). Each hole with exactly one unordered pair of old sites witnessing a progression must lie **strictly to the left of both old sites**. Otherwise swapping a smaller member of the pair for the hole gives a cap of the same size with larger sum. In particular every nontrivial uniquely represented midpoint \(h=(a+b)/2\) has some further endpoint-type representation \(h=2u-v\) with \(u,v\in A\). This conclusion only uses uniquely represented *unordered midpoint pairs*; other midpoint pairs can themselves supply blocking when the representation is not unique.

More generally fix any real weight \(w\) and among maximum sets maximize \(\sum_A w\). In the unique-pair case both old weights are at least \(w(h)\). All superlevel sets of this one fixed weight therefore satisfy the following implication simultaneously. If a uniquely witnessed hole is inside the superlevel set, its entire old witness pair is inside as well. This can be applied to a prescribed Bohr weight; the chosen maximum is allowed to depend on that weight.

## Exact finite tests and the missing step

**PROVED ON PAPER.** There is an infinite family in which every one-site release count is exactly zero. Let \(C_d\) consist of the \(d\)-digit ternary words using 0 and 1, regarded as integers in \([0,H]\) with \(H=(3^d-1)/2\). This set is a cap by the carry-free digit equations. For a missing \(h\), leave all its 0 and 1 digits unchanged and replace each digit 2 by 1 to obtain \(u\), or by 0 to obtain \(v\). Then \(v<u<h\) and \(h+v=2u\). The reflection \(h\mapsto H-h\) preserves \(C_d\), so the same construction for the reflected hole gives a second pair of old witnesses strictly above \(h\). The two pairs are disjoint. The family has \(2^d\) points, polynomially fewer than \(r_3(H+1)\) for large \(d\) by Behrend's bound. Thus an absence of one-site repairs can persist across scales in suboptimal sets. [Behrend's lower bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

**PROVED ON PAPER.** There is also a limitation on *uniformly random* donor choices in a dense maximal cap of size \(n\). For a hole \(x\), let \(W_x\) be its number of unordered old blocking pairs. They partition into three matchings. Write each nonzero offset from \(x\) uniquely as \(\pm2^j m\), \(m\) positive and odd. A pair either joins opposite signs at the same \(j,m\), or joins exponents \(j,j+1\) of the same sign and \(m\). Take all sign-changing edges as one matching, then split the latter edges by the parity of the smaller exponent. There is a matching of size \(\nu\ge\lceil W_x/3\rceil\). For a uniformly random \(r\)-subset \(R\) of \(A\), releasing \(x\) requires hitting each of the \(\nu\) disjoint pairs. A union bound over endpoint choices gives
\[
 \Pr(x\in H_R)\le 2^\nu (r)_\nu/(n)_\nu
 \le (2r/n)^\nu
\]
with the first numerator interpreted as zero if \(r<\nu\). Even using just one pair per hole gives \(\mathbb E|H_R|\le 2r(N-n)/n\) for every \(r\ge1\). Consequently, when \(n/N^{2/3}\to\infty\), this mean divided by \(r\) is \(o(\sqrt n)\). Parseval already gives \(M\ge\sqrt{P n(1-\alpha)/(P-1)}\), of order at least \(\sqrt n\) for an integer cap as \(N\to\infty\) (even partition into consecutive triples bounds \(\alpha\le2/3+O(1/N)\)). Thus inserting only the *mean* number of released sites into (2) cannot yield an above-Parseval frequency on the density scale of integer maximizers. A coordinated choice of donors or a stronger use of the mixed Fourier phases could still matter.

**COMPUTED.** Enumeration of every integer maximum through \(N=28\) finds that every maximum at \(N=14,15,20,24,26\) has no released site after *any* one deletion. At \(N=19\), the 220 maxima have between zero and four holes with one unordered witness; the largest number of sites released by a single deletion ranges from zero to three. Thus a universal positive lower bound on the one-site release count already fails for some exact maxima. The checker also verifies the complete conflict-graph condition separately for every donor in every maximum enumerated. [Enumeration](../work/phase33_extremal_explore.py) · [Output](../work/phase33_extremal_explore.log)

**COMPUTED.** A second checker replayed 2,394 choices of one, two and three deletions on selected exact maxima through \(N=22\). It checks integer conflicts, the conditional sampling inequality, finite-field completion counts, the oriented witness condition, and both disjoint ternary witnesses at every hole through \(d=9\). [Multi-site referee](../work/phase33_extremal_swaps.py) · [Output](../work/phase33_extremal_swaps.log)

**IDEA.** Inequalities (1)–(2) turn a sufficiently productive local exchange into a nonzero-frequency correlation. They do not ensure such an exchange exists. A route to an upper bound would have to force many available sites after few deletions, with useful scale and bias, or exploit the complementary case in which all small deletions leave few sites. The known almost-extremizers with small Fourier coefficients need only be close on a logarithmic scale; their absolute deficit \(\Delta\) can be much larger than \(\alpha^{-1}\), where these inequalities become vacuous. [Earlier near-extremal construction and its quantifiers](Near-extremal-caps-with-uniform-Bohr-densities.md)
