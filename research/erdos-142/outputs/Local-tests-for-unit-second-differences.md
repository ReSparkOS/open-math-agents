# How many sites must a fractional test inspect?

**PROVED ON PAPER.** Let \(K(m)\) count the maximum number of ordinary index progressions on which an integer sequence has second difference one, when it has second difference zero on no proper index progression. A fractional upper bound allowed to inspect any \(w\) sites at a time, with arbitrary nonnegative weights, captures the scale \(K(w)/w^2\) up to absolute factors, independently of \(m\). Even using signed linear tests on arbitrary \(w\)-site subsets cannot prove a saving \(\exp[-c\sqrt{\log m}]\) unless \(w\) grows as a fixed positive power of \(m\). This conclusion concerns linear inequalities on single-progression marginals. [Definition and transfer between \(K\) and the integer Roth problem](Unit-second-differences-on-an-integer-graph.md)

## The local relaxation

Put \(I_m=\{0,\ldots,m-1\}\). For an integer site set \(S\), let \(\mathcal A(S)\) consist of the triples \((a,b,c)\) in \(S\) with \(a<b<c\) and \(a+c=2b\). Write \(P_m=|\mathcal A(I_m)|=\lfloor(m-1)^2/4\rfloor\). A realizable mask is the \(0,1\) vector on \(\mathcal A(S)\) whose ones mark \(f(a)+f(c)-2f(b)=1\), for an integer labeling of \(S\) with every such difference nonzero. Let \(C(S)\) be the convex hull of the realizable masks. Let \(C^\downarrow(S)\) additionally allow decreasing coordinates to any nonnegative values. This latter set imposes exactly the valid local upper inequalities with nonnegative weights.

For \(3\le w\le m\), maximize \(\sum_e x_e\) over nonnegative variables for \(e\in\mathcal A(I_m)\), requiring \(x|_{\mathcal A(S)}\in C^\downarrow(S)\) for **every** \(S\subseteq I_m\) with \(|S|\le w\). Call the optimum \(H^\downarrow_w(m)\). Replacing every \(C^\downarrow(S)\) by \(C(S)\) defines \(H_w(m)\). Both upper-bound \(K(m)\). They allow arbitrary overlaps among tests; only the single-progression variables must agree across overlaps. A relaxation recording joint distributions on overlaps would be a stronger model.

**PROVED ON PAPER.** Uniformly for \(3\le w\le m\),
\[
 \frac{1}{41472}\frac{K(w)}{P_w}
 \ \le\ \frac{H^\downarrow_w(m)}{P_m}
 \ \le\ 72\frac{K(w)}{P_w}.                                      \tag{1}
\]
Also, for an absolute \(C\),
\[
                 \frac{H_w(m)}{P_m}\ge\exp[-C\sqrt{\log(w+1)}].    \tag{2}
\]
The constants in (1) are convenient explicit choices. In particular all the stated local tests at \(w=m^{o(1)}\), even with signed coefficients and exact local masks, are compatible with total mass at least \(m^2\exp[-o(\sqrt{\log m})]\).

### A fractional cover by prime-cycle charts

Choose a prime \(2m<p<4m\), and sample a uniformly random affine bijection \(\phi(i)=ai+b\bmod p\). The chart consists of all \(i\in I_m\) whose image is in \(I_w\). There are at most \(w\) sites. A midpoint equation holds on these sites if and only if it holds in their image as an ordinary midpoint equation, with the same middle. Indeed both defects have absolute value below \(p\), and the modular equivalence holds in both directions. The order of the endpoints is immaterial.

Consequently any local mask on the chart has at most \(K(w)\) successes: transfer the values to its image and fill unused sites of \(I_w\) one by one, avoiding the finitely many new values that would create a zero on an index progression. This bound also holds for \(C^\downarrow\). For any fixed proper index progression its image has uniform midpoint and uniform nonzero signed step in \(\mathbb F_p\). Exactly \(2P_w\) of the \(p(p-1)\) possibilities lie fully in \(I_w\). Thus every global progression receives exactly the same coverage, and averaging gives
\[
                 H^\downarrow_w(m)\le\frac{p(p-1)}{2P_w}K(w).
\]
Use \(P_m\ge m^2/9\) and \(p<4m\) for (1). The inverse affine charts need not be ordinary short progressions inside \(I_m\). Allowing arbitrary \(w\)-site subsets makes this cover valid.

### A matching obstruction for nonnegative tests

First, given an optimal height \(f\) on \(I_q\), replace its values by \(g_i=f(i)+Li\) with \(L>4\max_i|f(i)|+1\). The values of \(g\) are distinct and form an ordinary progression-free integer set. On a numerical midpoint equality among these values the indices would have to form an ordinary index progression, which the zero-difference hypothesis rules out. Among cyclic index progressions modulo an odd prime \(q\), the fraction with height difference one is **exactly** \(2K(q)/(q(q-1))\): a wrapped progression has nonzero ordinary index defect and its linear tilt is too large. Also \(K(q)\ge K(w)\) for \(q\ge w\) by filling unused sites.

Fix an arbitrary \(S\) of at most \(w\) integer sites, with no restriction on its diameter. Choose a prime \(24w<q<48w\), and independent uniform \(\theta,t\) on \(\mathbb R/q\mathbb Z\). Assign site \(i\) the nearest integer bin to \(\theta i+t\), modulo \(q\), and discard bins used by more than one site. For a fixed index progression \((j-d,j,j+d)\), bin centers form a modular progression whenever the fractional errors of \(\theta j+t\) and \(\theta d\) satisfy \(|e_1|+|e_2|<1/2\). Those errors are independent uniform in the centered unit interval; the diamond has probability \(1/2\). For two different sites, landing in the same bin requires their displacement, uniform modulo \(q\), to have circular distance at most one from zero, an event of probability at most \(2/q\). A union bound shows the three sites survive in distinct bins forming a modular progression with probability at least \(1/2-6w/q\ge1/4\).

Apply an independent uniformly random affine bijection of \(\mathbb F_q\) to the bin addresses, labeling them by the \(g_i\) above. Extend to the discarded sites using fresh distinct heights that keep the whole height set progression-free. This produces an admissible local sequence. Each specified local index progression succeeds with probability at least \(K(q)/(2q(q-1))\ge K(w)/(4608w^2)\). Thus the vector constant at the latter value lies in every local downward hull, without selecting a common joint law on all \(m\) sites. Since \(P_w\ge w^2/9\), this proves the other direction of (1).

### Exact local marginals for signed tests

For an ordinary affine window of at most \(w\) consecutive ranks, place its ranks in a prime cycle of order between \(w\) and \(2w\). A uniform affine bijection followed by \(g\) gives exactly the same success probability to every local progression. The following argument works even for sites not lying in such a window.

**PROVED ON PAPER.** Any \(s\ge3\) distinct integers admit an injective map into an odd prime cycle of order \(q=O(s^3)\) preserving every ordinary midpoint equation. To see this, use the integer matrix of their ordinary midpoint rows \((1,-2,1)\). Let \(r\) be its rank. Use independent rows and an invertible \(r\)-column minor of determinant \(D\) to build a rational kernel basis with integer entries: for one nonpivot coordinate set its value to \(D\), the other free coordinates to zero, and solve for the pivots by Cramer's rule. Every entry has absolute value at most \(6^{r/2}\) by Hadamard's inequality. For rank zero use the unit basis. For any pair of sites some basis vector separates them because the original distinct integer coordinates form a kernel vector.

Choose an integer linear combination of these basis vectors with distinct entries. Successively choose coefficients in \(\{0,\ldots,\binom{s}{2}\}\), dealing with the site pairs whose last differing basis vector is the current one. Each pair prohibits at most one value. The resulting labels have absolute value at most \(s\binom{s}{2}6^{s/2}\). The logarithm of the absolute product of all their pairwise differences is therefore \(O(s^3)\). There is an odd prime \(q=O(s^3)\) dividing none of these differences, by the elementary Chebyshev bound \(\sum_{\ell\le x,\,\ell\ {\rm prime}}\log\ell\gg x\). For completeness, \(\binom{2n}{n}\ge4^n/(2n+1)\) divides \(\operatorname{lcm}(1,\ldots,2n)\), as each prime exponent in the binomial coefficient is at most \(\lfloor\log_\ell(2n)\rfloor\) by the factorial valuation formula. Prime powers of exponent at least two contribute only \(O(\sqrt n\log n)\) to the logarithm of this least common multiple. Reducing the distinct labels mod \(q\) gives the required map.

Now for each \(S\) use this map followed by a fresh uniform affine bijection and the labels \(g\). The values are a cap and every member of \(\mathcal A(S)\) has **the same** success probability \(2K(q)/(q(q-1))\), whether or not any extra modular midpoints occur. Mix with the zero-success mask, realized by \(f(i)=2i^2\), to obtain any smaller common marginal. The previously established transfer from three rich cap lists to \(K\), together with the Behrend construction, gives \(K(q)/q^2\ge\exp[-O(\sqrt{\log(q+1)})]\) for all \(q\ge3\). Since every required prime is \(O(w^3)\), one may choose the lower bound in (2) uniformly for all local subsets. Subsets with no progression impose no constraint. This proves (2) in the exact convex hull, with no free coordinatewise thinning. [Transfer to \(K\)](Unit-second-differences-on-an-integer-graph.md) · [Explicit rich three-role construction](Comparing-addition-counts-with-Behrend-spheres.md)

**COMPUTED.** For \(I_9\) all 342 affine charts in the prime cycle of order 19 were checked. Every one of the sixteen index progressions was covered respectively 2, 8, or 18 times at widths 3, 5, or 7. The referee also constructs small modular models for three different eight-or-fewer-site patterns, including an arithmetic progression whose original spacings are multiples of every prime up to 43, and checks the identical local mask marginals by exact enumeration. It does not search for an optimum of \(K\) at any size. [Standard-library checker](../work/phase45_local_tests.py) · [Transcript](../work/phase45_local_tests.log)
