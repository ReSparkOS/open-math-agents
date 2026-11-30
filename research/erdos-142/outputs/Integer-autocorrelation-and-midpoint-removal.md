# Identical difference counts can conceal almost complete midpoint removal

**PROVED ON PAPER.** For all sufficiently large \(N\) there are equally large \(A,B\subseteq\{0,\ldots,N-1\}\) with the following properties.

* Every signed difference has exactly the same number of representations in \(A\) and \(B\).
* For every \(j\ge1\), their \(j\)-fold sumsets have the same cardinality. For every \(j\ge5\), the sumsets themselves coincide.
* \(A\) is progression-free. Every progression-free subset of \(B\) has size \(o(|B|)\).
* They can have size at least \(N\,2^{-(c_*+o(1))\sqrt{\log_2 N}}\), where \(c_*=2\sqrt{\log_2(1/\theta_*)}\) is the [critical-cut coefficient](Critical-cut-reproduction.md). For any prescribed \(D>0\), \(B\) can simultaneously have at least \(|B|(\log N)^D\) oriented proper three-term progressions.

Thus even exact two-point data and the entire sequence of sumset sizes leave the fraction that must be removed to eliminate progressions undetermined. The argument concerns these statistics of the full set; a proof using more localized information or the phases of Fourier coefficients may distinguish the two sets.

## Two finite witnesses

**COMPUTED.** The six-point integer sets \(\{0,1,4,5,11,13\}\) and \(\{0,3,7,11,12,13\}\) have the same signed difference counts. The first contains no proper midpoint triple; the second contains \((3,7,11)\) and \((11,12,13)\) in increasing order. The diameter 13 is minimal for such a discrepancy. The checker examines all 8,191 subsets with positive diameter at most 13 normalized to contain both 0 and their diameter. It groups them by the complete vector of difference counts. [Exact checker](../work/phase18_integer_autocorrelation.py)

**PROVED ON PAPER + COMPUTED.** The stronger construction uses \(X=\{0,1,3\},Y=\{0,7,19\}\) and the nine-point alphabets
\[
P=X+(19-Y)=\{0,1,3,12,13,15,19,20,22\},\qquad
Q=X+Y=\{0,1,3,7,8,10,19,20,22\}.
\]
Each addition is direct. The generating polynomial of \(Q\) is \(X(z)Y(z)\), and that of \(P\) is \(X(z)z^{19}Y(z^{-1})\), with a set name denoting its indicator polynomial. Multiplying each polynomial by its own reverse gives identical Laurent polynomials, whose coefficients count signed differences. This direct-sum reflection is a standard homometry construction. [Averkov and Langfeld](https://arxiv.org/abs/1412.7676)

The alphabet \(P\) is a cap, while \(Q\) has exactly \((0,10,20)\) and \((1,10,19)\) in increasing order. The cardinalities of \(jP,jQ\) for \(j=1,2,3,4\) are respectively \(9,35,63,87\) on both sides. Direct addition gives \(5P=5Q=[0,110]\setminus\{109\}\), using integer intervals throughout. By induction, for every \(j\ge5\),
\[
jP=jQ=[0,22j]\setminus\{22j-1\}.
\]
Indeed adding either 0 or 22 to the previous set covers the indicated next set. The one missing point would require a deficit of one from the attainable maximum; neither alphabet contains 21.

## An arbitrary progression-free high block

**PROVED ON PAPER.** For any \(t\ge1\) define \(P_t\) and \(Q_t\) by using the corresponding alphabet in \(t\) base-89 digit positions. For any integer cap \(C\subseteq[0,M-1]\), set
\[
A=P_t+89^t C,\qquad B=Q_t+89^t C.
\]
They have \(9^t|C|\) points each. Indicator polynomials factor as one scaled factor per digit times the common factor \(C(z^{89^t})\), proving identical signed difference counts. For \(j\le4\), each low digit sum is at most \(4\cdot22=88\); uniqueness of expansion gives \(|jA|=|jC||jP|^t=|jB|\). For \(j\ge5\), the same set of low digit sums and the same high sums occur on each side. Carries do not affect this set equality.

For a midpoint equation reduce modulo 89 at consecutive digit positions. Each digit discrepancy has absolute value at most 44, so it vanishes as an ordinary integer. The high coordinates then give a midpoint row in \(C\), necessarily constant. Counting triples \((x,y,z)\) with \(x+z=2y\), including the constant triples, gives exactly \(9^t|C|\) for \(A\) and \(13^t|C|\) for \(B\). Thus the number of ordered proper triples per letter on the second side is \((13/9)^t-1\).

For the removal assertion, fix the high coordinate and partition \(Q^t\) according to the positions taking letters in \(\{0,10,20\}\) and the values at the other positions. A fibre with \(s\) such positions is a ternary cube. Each combinatorial line gives a true integer progression: its three words agree off the nonempty wildcard set, and the wildcard digits take \(0,10,20\) in turn. Write \(d_s\) for the largest density of a subset of \([3]^s\) without a combinatorial line. The density Hales–Jewett theorem gives \(d_s\to0\). For a uniform word the number of ternary positions has distribution \(\mathrm{Binomial}(t,1/3)\), which tends to infinity in probability. The proportion of a cap in \(B\) is at most \(\mathbb E d_s=o(1)\), uniformly in \(C\). [Polymath, *A new proof of the density Hales–Jewett theorem*](https://annals.math.princeton.edu/2012/175-3/p06)

An elementary finite certificate also follows: use the first position carrying one of the three eligible letters and vary it over that triple. This partitions the words having an eligible position into disjoint proper progressions, covering a fraction \(1-(2/3)^t\) of \(B\). At least one third of the covered points must be removed.

## Density of the examples

**PROVED ON PAPER.** Put \(M=\lfloor N/89^t\rfloor\) and use a largest cap \(C\subseteq[0,M-1]\). For \(t\to\infty\) with \(t=o(\sqrt{\log N})\), the critical-cut lower bound for \(|C|\) and the exact factor \(9^t\) yield
\[
|A|=|B|\ \ge\ N\,2^{-(c_*+o(1))\sqrt{\log_2 N}} .
\]
Indeed \(89^tM\ge N/2\) eventually, \(\log M\le\log N\), and the extra logarithmic cost is \(t\log_2(89/9)\). Choosing \(t=\lceil\log(1+(\log N)^D)/\log(13/9)\rceil\) gives the stated number of proper triples. Alternatively for fixed \(\varepsilon>0\) one may take \(t=\lfloor\varepsilon\sqrt{\log_2 N}/(2\log_2(89/9))\rfloor\). The resulting sets have size at least \(N\,2^{-(c_*+\varepsilon)\sqrt{\log_2 N}}\) eventually and the proper-triple count per letter is \(2^{\Omega(\varepsilon\sqrt{\log N})}\). These are transfers of an integer cap construction into a pair with equal autocorrelation; they leave the asymptotic upper bound on \(r_3(N)\) open.

**COMPUTED.** A direct two-digit replay with \(C=\{0,1,3,4\}\) produces two sets of 324 integers, verifies the full difference histograms and sumsets through order five, and counts zero versus 176 unordered proper progressions. The specified packing consists of 60 disjoint triples. [Verifier](../work/phase18_integer_autocorrelation.py) · [Output](../work/phase18_integer_autocorrelation.log)
