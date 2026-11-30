# Identical difference data arbitrarily close to the extremal scale

**PROVED ON PAPER.** Let \(r_3(N)\) be the actual maximum size of an integer progression-free subset of \([0,N-1]\). For every function \(g(N)\to\infty\), all sufficiently large \(N\) admit sets \(A,B\) in this interval with
\[
 |A|=|B|\ge r_3(N)/g(N).
\]
Their signed difference counts agree at **every** difference. Their \(j\)-fold sumsets have equal cardinality for **every** \(j\), and the sumsets themselves coincide for \(j\ge5\). Yet \(A\) is progression-free and every progression-free subset of \(B\) has size \(o(|B|)\). In particular, for every fixed \(\delta>0\) there is a fixed \(c_\delta>0\) such that \(|A|=|B|\ge c_\delta r_3(N)\) and a progression-free subset of \(B\) retains at most a \(\delta\) fraction. These estimates require no assumption on the unknown growth of \(r_3\).

## Counting digit sums through carries

**LEAN-CHECKED.** The [seed proof](IntegerHomometrySeed.lean) verifies the full signed difference multiset and the ordinary progression lists. The [radix proof](IntegerHomometryRadix.lean) checks the concrete carry matrices. The amplification and comparison with the true maximum below are proofs on paper. [Kernel transcript](../work/phase18_integer_homometry_lean.log) · [How a phase-sensitive statistic distinguishes the sets](Recovering-the-missing-midpoint-phases.md)

Use the [nine-point integer alphabets](Integer-autocorrelation-and-midpoint-removal.md)
\[
 P=\{0,1,3,12,13,15,19,20,22\},\qquad
 Q=\{0,1,3,7,8,10,19,20,22\}.
\]
They have identical signed difference counts by reflection of a direct summand. Counting ordered midpoint rows, including constant ones, gives 9 for \(P\) and 13 for \(Q\). Take radix \(b=45\). For \(t\) low digits choose either alphabet independently in every position, with an arbitrary progression-free high block \(C\subset[0,M-1]\). There are \(9^t|C|\) integer words. Their difference polynomials factor into scaled digit and high-block factors, so all choices have the same full autocorrelation. Midpoint discrepancies per digit have magnitude at most 44, so every integer midpoint equation holds digit by digit, including a constant row on \(C\). If \(s\) positions use \(Q\), the total ordered row count is exactly \(9^{t-s}13^s|C|\).

For \(1\le j\le4\), write \(H=jP\) or \(jQ\). For any finite integer set \(Z\) define \(v(Z)=(|Z|,|Z+\{0,1\}|)^\mathsf T\). For \(e=0,1\), every residue fibre of \(H+[0,e]\) mod 45 consists of zero, one or two values; in the last case they differ by 45. If \(s_e\) fibres are single and \(d_e\) double, disjointly counting the output residues gives
\[
 v(H+45Z)=
 \begin{pmatrix}s_0&d_0\\s_1&d_1\end{pmatrix}v(Z).
\]
A singleton in the upper layer translates \(Z\) by one, which preserves its size. A double fibre contributes \(|Z\cup(Z+1)|\). This formula holds for *every* high set \(Z\), even if its translates overlap heavily.

**COMPUTED.** The matrices are identical for both alphabets.

| Sum order | First row | Second row |
|---:|---:|---:|
| 1 | \((9,0)\) | \((15,0)\) |
| 2 | \((35,0)\) | \((40,1)\) |
| 3 | \((27,18)\) | \((23,22)\) |
| 4 | \((3,42)\) | \((0,45)\) |

Iterating from \(Z=jC\) proves the sumset-size equality, including mixed choices of digits. For \(j\ge5\), \(jP=jQ=[0,22j]\setminus\{22j-1\}\), as proved in the [seed construction](Integer-autocorrelation-and-midpoint-removal.md). All the resulting sumsets coincide as sets.

Radix 45 is minimal among ordinary radices larger than 22 using unrestricted copies of this alphabet \(P\). **COMPUTED:** for every \(23\le b\le44\) a row of \(P\) has discrepancy \(x+z-2y=\pm b\); another row has the opposite unit discrepancy. Combining them in the low and high digit produces a proper integer progression in \(P+bP\). [Exact checker](../work/phase18_carry_homometry.py)

## Comparison with the true optimum

**PROVED ON PAPER.** If \(N\ge45^t\), choose \(M=\lfloor N/45^t\rfloor\ge1\) and take \(C\) of size \(r_3(M)\). All the words fit in \([0,N-1]\). Partitioning the interval into \(\lceil N/M\rceil\le2\cdot45^t\) consecutive blocks shows \(r_3(N)\le2\cdot45^t r_3(M)\). Thus each set in the family has size at least
\[
 \frac{r_3(N)}{2\cdot5^t}.
\]
Taking \(g(N)\to\infty\), choose \(t=\lfloor\min(\log_5(g(N)/2),\tfrac12\log_{45}N)\rfloor\), which tends to infinity. The all-\(P\) choice is a cap. In the all-\(Q\) choice each low digit belongs to the ternary progression \(\{0,10,20\}\) independently with probability \(1/3\). Freeze the other digits and their positions. A typical remaining fibre is a ternary cube of growing dimension; every combinatorial line is a true integer progression. Density Hales–Jewett therefore bounds the surviving cap fraction by a quantity tending to zero. For fixed \(\delta\) choose one sufficiently large \(t=t(\delta)\) and put \(c_\delta=1/(2\cdot5^t)\). [Removal proof in full](Integer-autocorrelation-and-midpoint-removal.md) · [Density Hales–Jewett](https://annals.math.princeton.edu/2012/175-3/p06)

A finite tradeoff follows without density Hales–Jewett. Put \(u\ge1\), take \(t=\lceil\log_{13/9}(1+u)\rceil\), and suppose \(N\ge45^t\). The all-\(Q\) partner has at least \(u\) ordered proper rows per occupied point and the all-\(P\) partner has zero, while their common size is at least \(r_3(N)/(10(1+u)^{\log(5)/\log(13/9)})\). A disjoint family of proper triples covers a fraction \(1-(2/3)^t\) of the all-\(Q\) set.

**Scope.** These examples restrict what can be recovered about a particular set, even near the extremal scale, from its global pair data and sumset sizes. They do not rule out proving a size upper bound that is valid for both partners. They give no improvement to either unrestricted bound for \(r_3(N)\). [Exact finite replay](../work/phase18_carry_homometry.log)

