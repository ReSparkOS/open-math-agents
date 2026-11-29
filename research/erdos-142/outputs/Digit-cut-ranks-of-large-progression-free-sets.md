# Most digit cuts of a large progression-free set have high matrix rank

**PROVED ON PAPER.** Let a nonempty set \(A\subseteq\{0,\ldots,2^D-1\}\) contain no nonconstant three-term arithmetic progression. Cut each binary word after its first \(j\) digits. Form a matrix indexed by prefixes and suffixes, with nonzero entries precisely on the words in \(A\). Write \(R_j\) for the least possible rank, allowing *any* field and *any* nonzero weights on those entries. These choices may differ from cut to cut.

If \(|A|\ge 2^{D-C\sqrt D}\) for a fixed \(C\), then for every fixed \(\eta>0\) and all sufficiently large \(D\), at least \((1-\eta)D\) cuts have

\[
R_j\ge 2^{c(C,\eta)D^{1/16}}
\]

for some \(c(C,\eta)>0\). This applies in particular to maximizers for \(r_3(2^D)\), by Behrend's construction or the [seven-polygon lower bound](SevenPolygonBaseTwo.lean). It also applies to every set meeting the displayed size threshold. The exponent here uses the [Bloom–Sisask upper bound](https://arxiv.org/abs/2309.02353). This is a necessary condition on large sets. It gives an upper bound on their size when independent information on their ranks is available.

## A finite inequality with no asymptotic inputs

**LEAN-CHECKED.** Fix a prefix, an intervening digit with \(m\) possible values, and all possible suffixes. At the cut immediately following this digit, the number of digit values through which the prefix can continue is at most \(R\,r_3(m)\), where \(R\) is the rank of any matrix supported exactly on the set at that cut. Choose a basis of suffix columns. Each nonzero row is nonzero in at least one basis column. For a fixed prefix and a fixed basis column, varying the digit parametrizes an ordinary arithmetic progression in the integer interval. At most \(r_3(m)\) of these positions belong to \(A\). Taking the union over the basis columns proves the bound. Lean also verifies the two-block count given by multiplying this bound by the Roth number of the suffix block. [Lean lemma over arbitrary fields](DigitCutRank.lean) · [Kernel log](../work/phase11_digit_cut_lean.log)

**PROVED ON PAPER.** Choose an ordered decomposition into mixed-radix digits with sizes \(m_1,\ldots,m_s\). Let \(R_i\) refer to the cut after the first \(i\) blocks. Counting the possible extensions of each surviving prefix and then multiplying yields

\[
|A|\le \Big(\prod_{i<s} R_i\Big)\prod_{i=1}^s r_3(m_i).
\tag{1}
\]

The final suffix is empty, so the last block has at most \(r_3(m_s)\) extensions. The column-basis proof uses the global matrix at the chosen cut, including when counting extensions of a single prefix. It therefore permits a different minimizing matrix at every cut. Equation (1) can be sharp: the subset with ternary digits in \(\{0,1\}\) has all cut ranks one, \(r_3(3)=2\), and exactly \(2^s\) points. In an integer midpoint equality for those digits, both sides have digits at most two, so coordinatewise equality forces all three words equal.

Write \(\rho_t=r_3(2^t)/2^t\) and \(H=\log_2(2^D/|A|)\). For any positive integer \(t\le D\) and \(R\ge1\) with \(R\rho_t<1\),

\[
\#\{1\le j<D:R_j\le R\}\ \le\ t-1+
  \frac{tH}{\log_2(1/(R\rho_t))}.
\tag{2}
\]

Discard the first \(t-1\) positions. Among the remaining cuts with rank at most \(R\), take the least one, discard that cut and the following \(t-1\) positions, and repeat. If there are \(h\) selected cuts then the original list counts at most \(t-1+th\). Every block ending at a selected cut has at least \(t\) digits. Partition its interval into aligned intervals of length \(2^t\) to bound its progression-free density by \(\rho_t\). Apply (1), using the trivial density bound one on the last block. It gives \(2^{-H}\le(R\rho_t)^h\), which proves (2).

For the headline result use \(\rho_t\le 2^{-b t^{1/9}}\) for all sufficiently large \(t\), with some absolute \(b>0\), by Bloom and Sisask. In (2) take \(R=2^{b t^{1/9}/2}\) and \(t=\lfloor\lambda D^{9/16}\rfloor\). The excluded number is at most \(t-1+(2C/b)\sqrt D\,t^{8/9}\). Choose the positive constant \(\lambda\) small enough that \((2C/b)\lambda^{8/9}<\eta/2\), and absorb the end positions for large \(D\). Then \(t^{1/9}\gg_{C,\eta}D^{1/16}\). More generally a local exponent \(0<a<1/2\) in place of \(1/9\) gives \(a/(2(1-a))\) in place of \(1/16\).

## Exact small case

**COMPUTED.** On \(\{0,\ldots,26\}\) use three ternary digits. The entry in the following table is the largest size with the *specified* two minimum ranks. Rows refer to the cut after the first digit and columns to the cut after the second.

| First rank | Second rank 1 | Second rank 2 | Second rank 3 |
|---|---:|---:|---:|
| 1 | 8 | 8 | 10 |
| 2 | 8 | 8 | 10 |
| 3 | 10 | 10 | 11 |

All 12 sets of maximum size 11 force rank three at both cuts over every field. Sets with both ranks at most two have at most eight points, a bound attained by the ternary-digit example above. One cut alone can have rank one in a ten-point set.

**COMPUTED + PROVED ON PAPER.** On four digits the rank-two bound is 18, exceeding the 16 points obtained from independent one-digit choices. The exact optimum for a product of \(t\ge1\) independently chosen four-digit blocks with those rank constraints is \(18\cdot16^{t-1}\). This follows from the carry possibilities of the blocks, certified by four independently verified unsatisfiability proofs. The argument allows different blocks and assumes that their permitted words are chosen independently. [Four-digit proof and certificates](Four-ternary-digit-width-two.md)

**PROVED ON PAPER.** For a matrix with three rows and a prescribed support, rank at most one is possible precisely when the nonempty support is a rectangle, with the empty case of rank zero. Rank at most two is possible over the rationals exactly when there is a nonempty subset of rows that intersects no column support in exactly one place. Necessity follows from any row relation by considering its nonzero coefficients. For sufficiency, use coefficients one on the chosen rows and zero on the rest. Each column then prescribes either zero, two, or three terms in the relation. Give the nonzero terms values summing to zero, using \(1,-1\) or \(1,1,-2\). This constructs the matrix. Necessity applies over every field, so the rational minimum is also the minimum over fields. The second matrix has three columns, so transpose it first.

**COMPUTED.** The Python verifier extends sets in increasing order and tests the row-relation criterion. The C++ referee enumerates independent choices for three blocks of nine integers, tests all common differences by bit shifts, and uses triangular minors. Python independently compares the rank criteria on all possible three-row column-support families. Both programs counted 293,822 sets and agreed on the maxima and the number attaining each entry. [Python verifier](../work/phase11_digit_cut.py) · [Independent C++ referee](../work/phase11_digit_cut_referee.cpp)
