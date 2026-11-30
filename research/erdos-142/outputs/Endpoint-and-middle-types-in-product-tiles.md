# What fixing all three label counts buys in a product tile

**PROVED ON PAPER.** Suppose a bounded measurable height is defined on finitely many disjoint measurable pieces \(S_i\) of positive Haar masses \(\theta_i\) in a torus. In a product of \(n\) copies retain words with a prescribed positive rational histogram \(p\): precisely \(np_i\) sites of each label. The histogram holds separately at the left endpoint, middle and right endpoint of every retained progression. The following tests use all three constraints. On the circle the best leading coefficient obtainable from the resulting scalar total-gap exponent is exactly \(2\sqrt2\), even allowing signed coordinate gaps. On higher-dimensional tiles the tests give a finite optimization for the exponent of each candidate.

## When can signed gaps cancel safely?

For an occupied row with independent uniform middle and step, write its label triple as \(t=(i,j,k)\), its gap as \(g=h_--2h_0+h_+\), and let \(\ell_t\) be the essential infimum of the gap restricted to that row type. Omit types of zero mass. Write \(v_t=e_i-2e_j+e_k\). Reversing the endpoints preserves the mass and the gap law.

**PROVED ON PAPER.** The following are equivalent.

1. For every admissible product length with histogram \(p\), the total gap is nonnegative almost everywhere on rows with all three histograms equal to \(p\).
2. There are real label offsets \(d_i\) such that \(v_t\cdot d\le\ell_t\) for all occurring types.

With these offsets, subtract \(d_i\) from the height on piece \(i\). Every corrected coordinate gap is nonnegative almost everywhere. The total gap on a histogram-balanced row is unchanged. Sites on this histogram have their total height translated by the same number \(n\sum_i p_i d_i\).

For necessity, the finite theorem of alternatives applied to the inequalities in 2 gives, on infeasibility, nonnegative weights \(a_t\) with \(\sum_t a_tv_t=0\) and \(\sum_t a_t\ell_t<0\). They can be chosen integer: normalize their sum to one and minimize the objective on the resulting rational polytope. A minimizing vertex is rational even for real costs. For every chosen type take \(a_t\) copies of both its orientations. Conservation makes the resulting three histograms identical. For sufficiently large admissible \(n\), fill the unused slots in the prescribed histogram with diagonal types \((i,i,i)\). On each positive-measure piece such rows of gap at most any positive tolerance have positive mass, by the [measurable small-gap theorem](Small-gaps-on-arbitrary-measurable-tiles.md). Choose every independent row sufficiently close to its essential infimum, or below that tolerance for a filler. This gives positive product mass of strictly negative total gaps. Thus failure occurs for every sufficiently large admissible length. The reverse implication is the offset cancellation above. [Lean certificate for cancellation](BalancedHistogramRows.lean)

## The exponent test and its integer consequence

**PROVED ON PAPER.** Work with a calibrated height as above. Call a type active if the essential infimum of its corrected gap is zero. For each active type suppose its unconditional gap mass on \([0,u]\) is at most \(C_t u^{\beta_t}\) for \(0<u\le1\), \(\beta_t\ge0\). Define
\[
 B(p)=\min_{\pi}\sum_t\pi_t\beta_t ,
 \qquad
 D(p)=\sum_i p_i\log_2(p_i/\theta_i).
\]
Here \(\pi\) is a probability distribution on the active triples with each of its three marginals equal to \(p\). Every diagonal type is active, by the preceding small-gap theorem, so the feasible region is nonempty. If \(B(p)>0\) and \(D(p)>0\), then
\[
 r_3(N)\ \ge\ N\,2^{-(2\sqrt{D(p)/B(p)}+o(1))\sqrt{\log_2 N}} .
\]
For fixed \(p\), an equivalent dual formula maximizes \(\sum_i p_i b_i\) subject to \(b_j+d_i+d_k-2d_j\le\beta_{ijk}\) on active types, assuming symmetric exponents under reversal. This follows from ordinary finite linear-program duality by averaging the two endpoint potentials. These exponent potentials are distinct from the initial offsets calibrating the signed height.

To prove the integer conclusion, the mass of the histogram words is \(2^{-nD(p)+O(\log n)}\) by the multinomial formula. Their total heights lie in an interval of length \(O(n)\). Split it into bins of width \(w\to0\). A row landing in any common bin has total gap at most \(2w\). Each inactive type has a fixed positive gap floor, hence is absent for all sufficiently small \(w\). For an active type the integral of the exponential of minus its gap times \(\lambda\ge1\) is at most \(K\lambda^{-\beta_t}\), using the layer-cake integral and a common fixed \(K\). Multiplying over independent coordinates and summing over at most \(s^{3n}\) label assignments for \(s\) pieces gives a total row probability at most
\[
            e^{2\lambda w}(s^3K)^n\lambda^{-nB(p)} .
\]
Use \(\lambda=nB(p)/(2w)\) and \(w=c\,n\,N^{-1/(nB(p))}\). Choose fixed \(c>0\) small enough that the probability above is at most the histogram mass divided by \(N\) for every sufficiently large \(n\). Sample integer sites by a Haar-uniform torus slope and independent offset. At every nonzero integer step the resulting middle and torus step are independent and uniform. Across the bins the expected number of surviving progressions is at most \(N^2/4\) times the row bound; delete one point per surviving progression. Some bin gives at least a constant times \(N\,2^{-nD(p)+O(\log n)}w/n\) surviving sites. Choose \(n\) nearest \(\sqrt{\log_2 N/(D(p)B(p))}\) among multiples of the histogram denominator. This proves the claim. [Earlier middle-only transfer](Middle-site-entropy-and-small-midpoint-gaps.md)

If the individual active sublevel masses also have lower bounds \(c_t u^{\beta_t}\) for small \(u\), this exponent is exact for the **total-gap event** along an infinite sequence of lengths. Take a rational minimizing vertex \(\pi\) and use any label assignment of joint type \(\pi\). For lengths divisible by its denominator, requiring every gap to be at most \(u/n\) gives mass at least \(c^n(u/n)^{nB(p)}\). This last estimate concerns total gap; requiring all three total heights to land in a specified bin is a stronger event.

## A sharp obstruction on the circle

**PROVED ON PAPER.** Set \(\theta=\sum_i\theta_i\), and consider any calibrated height on this support. Every diagonal exponent is at most \(1/2\) by the measurable small-gap theorem. If \(\theta>1/2\), the top level of the height has measure at least \(2\theta-1\). Indeed at every middle at least \(2\theta-1\) of the reflected endpoint pairs are occupied. Take typical occupied middles with heights approaching the essential supremum. Nonnegative gap forces both endpoint heights to approach the supremum on those pairs, proving the asserted atom. Each piece with positive intersection with this top level has a positive mass of exactly zero diagonal rows, by translation continuity applied to that intersection. Its diagonal exponent is zero. Consequently in all cases
\[
   \sum_i\theta_i\,4^{\beta_{iii}}\le1.
\]
For \(\theta\le1/2\) the sum is at most \(2\theta\). For \(\theta>1/2\) the pieces having zero exponent have total mass at least \(2\theta-1\), giving at most \(2\theta-(2\theta-1)\).

Using only diagonal triples in the minimization gives \(B(p)\le\sum p_i\beta_{iii}\). The log-sum inequality now gives \(D(p)\ge2\sum p_i\beta_{iii}\ge2B(p)\). Hence the coefficient certified by this transfer is at least \(2\sqrt2\). The open half-circle with its ordinary squared height attains this coefficient, since its gap is twice the squared step and its occupied area is \(1/2\). This ceiling is for a fixed, finitely labelled one-circle tile and the total-gap test. It permits arbitrary endpoint label dependencies and signed coordinate heights that pass the aggregate sign test. Scale-changing windows and exploiting the difference between three simultaneous bin hits and total gap remain open.

**COMPUTED + LEAN-CHECKED finite identities.** On three small arcs around the labels \(0,1/5,2/5\), write the height as squared displacement from the arc center plus one on the middle arc. The mixed row between the three centers has negative gap. For equal histograms across the three words only monochromatic coordinates can occur: square the label and sum the nonnegative second differences. The Lean proof verifies this combinatorial assertion. Arcs of radius \(1/100\) suffice since a modular label discrepancy cannot be a nonzero multiple of \(1/5\) within four such radii, and the integer label discrepancies range from \(-4\) to \(4\). The independent exact checker verifies finite alternatives and the dual exponent bounds. [Checker](../work/phase37_histogram.py) · [Results](../work/phase37_histogram.log) · [Lean transcript](../work/phase37_histogram_lean.log)

