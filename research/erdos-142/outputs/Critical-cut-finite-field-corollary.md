# The critical-cut constant in finite fields

**PROVED ON PAPER.** Put \(\theta_* =77/288+(5/96)\log(5/3)\), with natural logarithm. For each fixed odd prime \(p\), let \(b_p=\lceil p^2\theta_*\rceil\). Then
\[
r_3(\mathbb F_p^n)\gg_p \frac{b_p^{\,n/2}}{\sqrt n},
\qquad
\liminf_{n\to\infty}\frac{r_3(\mathbb F_p^n)^{1/n}}p
\ \ge\ \frac{\sqrt{b_p}}p\ \ge\ \sqrt{\theta_*}.
\]
Here \(r_3\) counts the largest subset with no three distinct points \(x,y,z\) satisfying \(x+z=2y\). In characteristic two no such triple exists, so \(r_3(\mathbb F_2^n)=2^n\) for this convention.

**COMPUTED.** The unrounded per-coordinate factor \(\sqrt{\theta_*}\) lies in \((0.5421868795433204,0.5421868795433205)\). The EHPS factor \(\sqrt{7/24}\) lies in \((0.5400617248673216,0.5400617248673217)\). The relative improvement in the factor is approximately \(0.39350218\%\). Hunter's Theorem 2 already gives the rounded alphabet size \(\lceil(7/24)p^2\rceil\). EHPS explicitly explain how a larger admissible area improves the finite-group bound. The input here is the new critical-cut area. [Hunter, Theorem 2, p. 10](https://arxiv.org/pdf/2401.16106v3#page=10) · [EHPS, Theorems 1.2–1.3, pp. 2–3](https://arxiv.org/pdf/2406.12290v1#page=3) · [Rational numerical checker](../work/phase17_critical_finite_field.py)

## Proof and order of limits

**LEAN-CHECKED INPUT.** For every \(0<\theta<\theta_*\), some measurable planar tile has area at least \(\theta\) and a bounded height satisfying the squared-chord midpoint inequality. This concerns finite admissible approximations to the limiting area. [Critical-cut exhaustion](CriticalCutExhaustion.lean) · [Admissibility](CriticalCutTile.lean) · [Reproduction instructions](Critical-cut-reproduction.md)

**PROVED ON PAPER.** Fix \(p\) first. Since \(b_p-1<p^2\theta_*\), choose a single such tile of area greater than \((b_p-1)/p^2\). Translating the \(p\times p\) grid uniformly on the torus gives expected intersection size strictly greater than \(b_p-1\), so some translate has at least \(b_p\) points. Retain exactly \(b_p\) indices \(D\subset\mathbb F_p^2\). Translation preserves midpoint equations, and distinct endpoints are distinct torus points. The inherited height therefore has positive gain on every nonconstant midpoint row in \(D\). This argument gives the ceiling even if \(p^2\theta_*\) happens to be integral.

Rank the distinct inherited height values starting from \(j=0\), and replace rank \(j\) by \(w=2^j-1\). In a nonconstant row at least one endpoint exceeds the middle's rank. If the middle has rank \(j\), the summed endpoint weights exceed \(2w(y)\) by at least one. In a constant row the gain is zero. Thus \(w\) is integer-valued in \([0,U_p]\), where \(U_p=2^{b_p-1}-1\).

For \(k\) independent uniform letters in \(D\), the total weight has variance at most \(kU_p^2/4\). By Chebyshev, an interval of length \(2U_p\sqrt{k}\) contains at least three quarters of the words by weight. Some single integer level therefore contains at least
\[
\frac{3b_p^k}{4(1+\lfloor 2U_p\sqrt{k}\rfloor)}
\]
words. This level is a cap in \(\mathbb F_p^{2k}\): a nonconstant midpoint row would gain at least one in some pair of coordinates, and all other pairs have nonnegative gain. Append a fixed coordinate for odd dimension. The chosen block and weight are fixed before \(k\) tends to infinity; no uniform bound on the original tile heights near \(\theta_*\) is required. [Earlier rounded-block transfer](Finite-group-consequence-of-the-planar-tile.md)

## Which rounded formulas increase

**PROVED ON PAPER + COMPUTED.** For odd primes, \(b_p>\lceil(7/24)p^2\rceil\) exactly when \(p\ge19\). It exceeds the previous eight-polygon ceiling \(\lceil(6937277575883/23625000000000)p^2\rceil\) exactly when \(p=29\) or \(p\ge37\). For example, at \(p=29\) the three ceilings are \(246,247,248\), respectively. These comparisons are between area-based guarantees. An optimized translate can have more letters; the earlier explicit 114-letter alphabet in characteristic 19 already exceeds the critical area-only guarantee of 107. [Earlier explicit alphabet](Finite-group-consequence-of-the-planar-tile.md)

For the first threshold, \(p^2\equiv1\pmod{24}\) for every prime \(p\ge5\). The ceiling rises as soon as \(p^2(\theta_*-7/24)>17/24\), which holds for all \(p\ge19\). For the second, the area difference already exceeds \(1/56^2\). The checker verifies the remaining primes using a rational enclosure of \(\log(5/3)=2\sum_{j\ge0}(1/4)^{2j+1}/(2j+1)\); a geometric tail bound and integer square roots also certify the numerical factors above. [Checker](../work/phase17_critical_finite_field.py) · [Transcript](../work/phase17_critical_finite_field.log)
