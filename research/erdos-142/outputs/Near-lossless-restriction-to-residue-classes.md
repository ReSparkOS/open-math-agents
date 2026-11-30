# Almost all the weight can survive on short progression-free residue classes

**PROVED ON PAPER.** Fix a length \(q\ge3\), an integer interval \([N]=\{0,\ldots,N-1\}\) with \(N\ge2\), and point weights \(0\le w_x\le1\) of total \(W>0\). For each increasing \(q\)-term progression \(R\) in the positive support, write \(d_R>0\) for its spacing and \(c_R=\min_{x\in R}w_x\). Set \(T=\sum_R c_R\). For \(m\ge2\), let \(e_m\) be the minimum total weight one has to delete to make **every residue class modulo \(m\)** progression-free, as a set of ordinary integers. Write \(\Lambda(p^a)=\log p\) for prime powers and 0 for other positive integers, and \(\psi(B)=\sum_{2\le m\le B}\Lambda(m)\), using natural logarithms.

For every \(B\ge2\),
\[
 \sum_{2\le m\le B}\Lambda(m)e_m
 \ \le\ \sum_R c_R\sum_{\substack{m\mid d_R\\2\le m\le B}}\Lambda(m)
 \ \le\ \sum_R c_R\log d_R\ \le\ T\log N. \tag{1}
\]
In particular some prime power \(m\le B\) allows one common deletion of total weight at most \(T\log N/\psi(B)\) after which **all** the fibers are caps. Formula (1) also bounds the total logarithmic weight of bad moduli by Markov's inequality, and one can restrict the sum to primes if desired, with \(\vartheta(B)=\sum_{p\le B}\log p\) in the denominator. At a fixed modulus only rows with \(m\mid d_R\) can lie within a residue class. Delete one minimum-weight point of each such row, counting a deleted point only once. Summing this bound gives (1) by unique prime factorization, since \(\sum_{m\mid d}\Lambda(m)=\log d\).

**PROVED ON PAPER.** Suppose all but \(s\) specified spacings have total row charge at most \(tW\), combined. Each specified spacing contributes at most \(W\), by charging its occupied starting sites, so \(T\le(s+t)W\). Put \(B=\max(2,\lceil(1+s+t)(\log N)^2\rceil)\). Chebyshev's classical estimate \(\psi(B)\gg B\) gives a modulus \(m\le B\) retaining at least \((1-O(1/\log N))W\) total mass with every fiber a cap. The constants do not depend on \(q\). For completeness, the central binomial coefficient is at least \(4^n/(2n+1)\) and divides \(\mathrm{lcm}(1,\ldots,2n)\), since each term in its prime-power valuation sum is zero or one. This gives the needed linear lower bound. Conversely, every prime power in \((n,2n]\) contributes its prime to that binomial coefficient. Thus \(\psi(2n)-\psi(n)\le 2n\log 2\); dyadic summation gives the linear upper bound used below.

If \(\ell=\lfloor N/(B\log N)\rfloor\ge1\), partition each residue into consecutive blocks of up to \(\ell\) visits at step \(m\), padding the last block with zero weights. All surviving blocks are caps and each has weight at most \(r_q(\ell)\). Across the \(m\) fibers the padded length is at most \(N+m\ell\le N(1+1/\log N)\). Consequently
\[
 \frac{r_q(\ell)}{\ell}\ \ge\
 \left(1-O\!\left(\frac1{\log N}\right)\right)\frac WN. \tag{2}
\]
A block attaining this lower density has an actual positive integer common difference throughout its unpadded part. The conclusion concerns an ordinary progression-free subset of the original host along that arithmetic progression. The constant-factor restriction gives a longer comparison length. This argument loses a polylogarithmic factor in length and preserves the original density up to a relative error tending to zero. [Constant-factor comparison at the natural scale](Sharp-integer-host-density-at-a-given-progression-budget.md)

**PROVED ON PAPER.** The logarithmic cost in obtaining even one useful small modulus is real for arbitrary hosts. Set \(D_B=\mathrm{lcm}(1,\ldots,B)\). The three-site host \(\{0,D_B,2D_B\}\) has one row, and for every \(2\le m\le B\) all three points lie in one residue class. Each such modulus requires deleting a third of its weight. Since \(\log D_B=\psi(B)\asymp B\), these examples preclude a uniform \(o(\log N)\) search cutoff for loss below one third, already at \(q=3\), \(T/W=1/3\), and \(N=2D_B+1\). The example establishes this obstruction for general hosts, including very sparse ones.

**COMPUTED.** The verifier enumerates every nonempty subset of \([9]\) and computes the *minimum* deletion to make every residue class progression-free, for lengths 3 and 4 and moduli 2 through 8. It checks (1) with exact integer products after exponentiating its integer-weight logarithmic sums, also for nonconstant point weights and the simultaneous-divisibility example. [Verifier](../work/phase33_residue_restriction.py) · [Transcript](../work/phase33_residue_restriction.log)

