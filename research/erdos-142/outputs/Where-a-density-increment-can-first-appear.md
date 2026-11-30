# A density increase can first become substantial at the square root of the interval length

**PROVED ON PAPER.** Let \(S\) be a three-term-progression-free set in \(\mathbb Z/p\mathbb Z\), with \(p\) prime, \(h=|S|\), and \(\alpha=h/p\). Suppose \(\alpha=p^{-o(1)}\) along a sequence of primes and \(\alpha\le1/4\). Put \(N=p^2\). For every fixed \(0<\varepsilon<1/10\) and sufficiently large \(p\), there is an ordinary progression-free set \(A\subset[0,N)\) with the following properties.

1. Its density is exactly \(\alpha^2\).
2. The density on **every** ordinary arithmetic progression of length at least \(C_\varepsilon\sqrt N\), whatever its start or stride, is between \((1-\varepsilon)\alpha^2\) and \((1+\varepsilon)\alpha^2\).
3. The **maximum** density on a progression of length at least \(\sqrt N\) is exactly \(\alpha\). An occupied residue class of stride \(p\) attains it at length \(p\).

Thus inspecting all longer progressions in this example can miss an increase by the factor \(1/\alpha\) at the very next scale. The following argument also controls actual addition rows in sets constructed in this way.

## One set

Independently for each \(a\in S\), choose a uniform cyclic translate \(S_a\) of \(S\). Take all \(a+pu\) with \(a\in S\), \(u\in S_a\), using representatives in \([0,p)\). A progression in this set first reduces to a progression in \(S\) modulo \(p\), so the three low digits agree. The high digits then form a progression in the same cyclic cap and also agree.

For an ordinary progression of length \(l\) and stride coprime to \(p\), each low digit occurs \(\lfloor l/p\rfloor\) or \(\lceil l/p\rceil\) times. Each site whose low digit is in \(S\) is occupied with probability \(\alpha\). Thus the mean count differs from \(\alpha^2 l\) by at most \(\alpha h=\alpha^2 p\). Replacing one random translate changes the count by at most \(\lceil l/p\rceil\). For \(l\ge p\), the bounded-differences inequality makes the probability of error above \(\varepsilon\alpha^2 l/2\) from its mean at most \(2\exp(-c\varepsilon^2\alpha^4 p)\), using \(h\le p\). There are polynomially many progressions, so these estimates hold simultaneously. For \(l\ge C_\varepsilon p\) their strides are smaller than \(p\), and taking \(C_\varepsilon\ge 2/\varepsilon\) proves the second claim.

For all \(l\ge p\) with stride coprime to \(p\), the mean is at most \(2\alpha^2l\) by the same count. The above concentration makes their density strictly less than \(\alpha\), since \(\alpha\le1/4\). The only progressions of length at least \(p\) and stride divisible by \(p\) in \([0,p^2)\) are full residue classes of length \(p\). Each occupied one has \(h\) sites in the set. This proves the exact maximum.

## Three sets and actual addition rows

**PROVED ON PAPER.** Fix \(\varepsilon,\kappa\in(0,1/10)\). There are equal-size integer caps \(X,Y\subset[0,N)\), \(Z\subset[0,2N)\), each with \(h^2\) sites. Write \(E\) for the number of ordinary rows \(x+y=z\). They can be chosen with \(E/h^4\asymp\alpha^2\). For every three ordinary progressions \(I,J,K\) in their respective domains, with a common stride, independently chosen starts, lengths between \(L\) and \(2L\), and \(L\ge C_{\varepsilon,\kappa}p\), put

\[
 V=|\{(x,y)\in I\times J:x+y\in K\}|.
\]

Whenever \(V\ge\kappa L^2\), their genuine row count is \((1+O(\varepsilon))(E/N^2)V\). Their respective occupied fractions are \((1+O(\varepsilon))\alpha^2,(1+O(\varepsilon))\alpha^2,(1+O(\varepsilon))\alpha^2/2\). The same count estimate holds with the output unrestricted. At input length exactly \(p\) some choice of the three low residues raises the success fraction among *occupied input pairs* by a factor of at least \(1/(2\alpha)\). Its output window has length \(2p\).

Choose low cyclic caps \(X_0=Y_0=S\), \(Z_0\) an affine image of \(S\), with modular row count \(E_0\in[\alpha h^2/2,2\alpha h^2]\). Indeed a random invertible affine image has mean count \(\alpha h^2\). Distinct inclusion indicators have nonpositive covariance by two-transitivity, and each possible sum has weight at most \(h\). The variance is at most \(\alpha h^3\), which proves existence for large \(p\).

Choose an independent random translate of the high cap \(S\) for every occupied low address in **each** role. For an output site also choose, independently and fairly, one of its two lifts \(c+pk\) and \(c+pk+p^2\). Exactly one representative is chosen for each occupied pair of digits. The three sets remain caps by the low-digit and high-digit argument. For a physical input pair whose low digits form a row of the low table, the two required high input digits and the required high output digit are occupied independently, with probability \(\alpha^3\). The output chooses the correct lift with probability \(1/2\). Pairs failing the low equation never contribute. In particular the expected global row density per potential input pair is \(\delta=(E_0/p^2)\alpha^3/2\asymp\alpha^6\).

For the long windows their stride is smaller than \(p\). Write the two input addresses in rank coordinates \((i,j)\). The potential pairs form an integer rectangle intersected with the strip \(u\le i+j\le v\), whenever the output has the compatible stride residue. Partition the rank plane into \(p\)-by-\(p\) squares. Every full square contains exactly one representative of every pair of low residues. The rectangle and the two strip boundaries meet \(O(L/p+1)\) squares along their edges, since their line segments have total length \(O(L)\). In each partial square a fixed residue pair occurs at most once. Therefore in the window each specified low pair occurs \(V/p^2+O(L/p+1)\) times. Summing this error over the \(E_0\) successful low pairs gives a relative error \(O(p/(\kappa L))\) in the expected genuine count. Take \(C_{\varepsilon,\kappa}\) large enough.

There are \(3h\) independent address blocks, grouping the output lift choices with their address. Changing one block affects at most \(O((L/p+1)L)\) pairs: there are at most \(O(L/p+1)\) sites at its low residue in the corresponding window and \(O(L)\) partners for each. With the output unrestricted, apply this bound to the possible outputs \(I+J\). Thus a deviation of \(\varepsilon\delta V\) has probability at most \(2\exp[-c\varepsilon^2\kappa^2\delta^2p]\). This beats a union bound over the polynomially many windows. The same calculation applies to the whole input square. The one-role occupancy estimates follow from the single-progression count, with the fair-lift factor for the output. This proves the long-window comparisons.

Every true row belongs to exactly one of the \(E_0\) eligible low input pairs. Some such pair contains at least \(E/E_0\) actual rows, with \(h^2\) occupied input pairs in its two columns. Its gain relative to the global fraction \(E/h^4\) is at least \(h^2/E_0\ge1/(2\alpha)\). This last assertion is deterministic once the ordinary table is nonempty.

## Relation to the upper-bound problem

**PROVED ON PAPER.** An integer cap of size \(h\) in \([0,m)\) supplies a cyclic seed at any prime \(2m<p<4m\); a modular midpoint equation there is already an ordinary one. A seed with density \(\exp[-(c+o(1))\sqrt{\log m}]\) gives one-set examples and input roles of density \(\exp[-(\sqrt2\,c+o(1))\sqrt{\log N}]\). This preserves the power and costs a factor \(\sqrt2\) in the coefficient. A separate [one-digit construction](Long-skew-progressions-can-miss-rich-addition-rows.md) preserves the leading coefficient and gives the longer cutoff \(N^{2/3+\nu}\). These examples constrain universal long-window strategies. They leave open the behavior of exact maximum caps and possible gains below the square-root scale.

**LEAN-CHECKED.** The cap-preservation lemma, allowing a different cap and a different choice of integer representatives in every high-digit fiber, compiled with Lean 4.33.1 and the three standard axioms. The uniformity statements are proved on paper. [Lean source](TwoDigitCap.lean) · [Axiom report](../work/phase50_two_digit_lean.log)

**COMPUTED.** The checker exhausts 11,664 small constructions at \(p=3\), checks the per-pair law and carry at larger primes, and compares predicted and actual row counts in more than two million windows on a seven-residue example. The finite counts test the identities in the proof. The concentration bound concerns growing primes. [Checker](../work/phase50_two_digit_windows.py) · [Transcript](../work/phase50_two_digit_windows.log)
