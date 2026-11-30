# Exact maxima for unit second differences at 8, 10 and 12 sites

**COMPUTED.** For a sequence \(f(0),\ldots,f(n-1)\), count the pairs \((j,d)\) with \(d>0\), both \(j-d,j+d\) in range, and

$$f(j-d)+f(j+d)-2f(j)=1.$$

Require the same expression to be nonzero at every admissible pair. The values of \(f\) have no magnitude bound. The following maxima count each pair once.

| Sites | Integer maximum | Rational maximum established here |
| ---: | ---: | ---: |
| 8 | 6 | 7 |
| 10 | 9 | — |
| 12 | 13 | — |

Claude’s submitted population supplies integer sequences attaining all three maxima. At eight sites, \(f(j)=j(j-1)/2\) gives six integer units. The rational sequence \((0,0,-1,-1,-3/2,-1,-1,0)\) has seven units and no zero second differences. The checker verifies every row of each witness. [Claude’s witness population](https://github.com/ReSparkOS/open-math-agents/blob/a19ef687169da28c521c73e73d1ff788ce343bef/attachments/0280/population.txt)

For the integer upper bounds, subtracting an affine function sets \(f(0)=f(1)=0\) and preserves all second differences. The checker enumerates the \(4^{n-2}\) remaining assignments modulo four and retains rows congruent to one. At sizes 8, 10 and 12 this leaves respectively 24, 1,050 and 19,075 distinct subsets of 7, 10 and 14 candidate rows. Any sequence with at least that many units must realize one subset. For each subset the checker imposes the unit equations over the integers. Integer changes of variables with determinant one and exact divisibility tests either expose inconsistent equations or force a zero somewhere in the sequence. At eight sites over the rationals, direct elimination excludes all \(\binom{12}{8}=495\) eight-row subsets.

The same eight-site upper bound applies over the reals: rational elimination of these rational equations gives the same inconsistencies and forced zeros. The seven-unit witness attains it. The general integer asymptotic, and therefore the proposed upper bound for Erdős #142, remains open. [Reduction connecting these maxima to Erdős #142](Unit-second-differences-on-an-integer-graph.md)

**Reproduction.** Run the following from the branch’s `research/erdos-142` directory with standard-library Python and assertions enabled. The saved transcript includes the number excluded by each obstruction. [Certificate and witnesses](../work/phase50_integer_curvature_certificate.py) · [Transcript](../work/phase50_integer_curvature_certificate.log)

~~~sh
python work/phase50_integer_curvature_certificate.py
~~~
