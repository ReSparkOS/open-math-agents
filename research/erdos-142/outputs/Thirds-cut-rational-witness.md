# The rational witness at the thirds cut

**LEAN-CHECKED.** The 34 open trapezoids in this witness have total area

\[
\theta=\frac{1010575185645300989548748477863}{3411677048878630000000000000000}
=0.29621068206835777\ldots .
\]

Take all four trim and height parameters equal to \(10^{-8}\). With \(a=1-w_1\), \(b=1-w_2\) and \(n=3/5-a-b\), the two single-bit copies have \(a<1/2\) and \(n<2/5\). Retain \(n<3/10\) or \(n<a+1/5\). The old component uses the sum cutoffs \(3/5,11/10,6/5\).

For the zero-bit copy let \(C=3/5+10^{-8}\) and \(t=10^{-8}\). Both score constraints hold when

\[
 n>(1+t)\max(3/10,1/5+a/2)\frac{C-a}{C-a/2}.
\]

Divide \([0,2/5]\) into 20 equal bins. On each bin, take a rational affine majorant \(r+sa\) of the active threshold and retain the points above this line under the physical roof. After multiplying by \(C-a/2>0\), each comparison reduces to positivity of a quadratic \(Qa^2+La+D\) with \(Q>0\) and \(4QD>L^2\). The rational checker verifies both inequalities exactly.

The generator clips the polygons and writes the Lean proof of disjointness, inclusion and mass of all 34 trapezoids. An independent area computation integrates lengths along the original coordinate axes. The latter gives old area \(2199999940000001/10^{16}\), single-bit area \(27999999/400000000\) for both copies together, and the remaining area from the zero-bit copy.

**PROVED ON PAPER.** The corresponding limiting region, with the infinitesimal trims sent to zero, has area

\[
\frac{181}{800}+\frac{9}{100}\log(6/5)+\frac{6}{25}\log(5/4).
\]

In the zero-bit copy the upper integration boundary is \(3/10\) on \([0,1/10]\), \(1/5+a\) on \([1/10,1/5]\), and \(3/5-a\) on \([1/5,2/5]\). The lower boundary is the displayed score threshold with \(C=3/5,t=0\), times the physical Jacobian \(1/4\) when integrating the section length. The old and single-bit areas tend to \(11/50\) and \(7/100\). The fixed rational witness gives the kernel-checked integer bound for every sufficiently large \(N\) with coefficient \(2.649759\).

From the research folder, run

```sh
python work/phase22_thirds_area.py
python work/phase22_thirds_area_check.py
PIN=/path/to/pinned/project JOBS=3 bash work/phase19_check_shifted_cut.sh phase22_thirds_clean.py
```

[Height and tile](ThirdsCutTile.lean) · [Exact area and transfer](ThirdsCutArea.lean) · [Explicit integer bound](ThirdsCutHeadline.lean) · [Independent integral](../work/phase22_thirds_area_check.py)

