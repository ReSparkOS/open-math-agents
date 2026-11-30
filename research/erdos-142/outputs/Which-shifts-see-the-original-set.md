# Which shifts see the original progression-free set?

**LEAN-CHECKED.** In the prime cycle of order 53 take
\[
 A=\{0,1,3,7,8,19,33,39,41,42,44\}.
\]
For a shift \(d\) put \(C(d)=|A\cap(A+d)|\) and \(H(d)=\sum_t C(t)C(t+d)\).
Translations preserve the squared norm of \(C\), so maximizing \(H(d)\) is exactly minimizing \(\sum_t(C(t+d)-C(t))^2\). Subtracting the spatial mean of \(C\) first gives the same maximizing shifts. Every maximum here excludes the zero shift.

| Shift | Members retained, \(C(d)\) | Pair-profile agreement, \(H(d)\) |
|---|---:|---:|
| \(\pm12\) | 4 | 298 |
| \(\pm14\) | 3 | 300 |

The displayed pairs of shifts are the unique raw and smoothed maximizing pairs, respectively. The set has no nonconstant three-term progression. The Lean kernel checked all four assertions about this explicit example with no axioms. This is an unsifted model of the transfer question. Bloom and Sisask and Raghavan use other functions and auxiliary sets. [Lean certificate](SmoothedShiftPeak.lean) · [Raghavan, §4](https://arxiv.org/html/2603.27045v3#S4)

**COMPUTED.** The maximum possible size is 11. An affine change of variable sends any two distinct occupied sites to 0 and 1. The finite verifier enumerates all normalized caps in increasing order, excluding the three forbidden completions of each pair. For every prime from 11 through 47, every maximum cap has a nonzero shift simultaneously maximizing both scores. At 53, precisely 110 of 770 normalized maxima have disjoint maximizing shifts. A set of size 11 has 110 ordered choices to normalize, so this also gives the fraction 1/7 of all labeled maxima. A separate target-size enumeration independently reproduced the 770 and 110 counts and ruled out size 12. [Reproducible enumeration](../work/phase21_raw_shift_pilot.py)

**PROVED ON PAPER.** If \(d\ne0\) in an odd prime cycle and \(C(d)>|A|/2\), then \(A\) contains a proper progression with difference \(d\). The members \(y\in A\) for which \(y-d\in A\) and the members for which \(y+d\in A\) form two sets of size \(C(d)\) inside \(A\); an intersection supplies the middle term. In the example even the actual maximum overlap is below that threshold.

**IDEA.** Test several promising shifts together and use actual local density as the success measure. For the local hypotheses of Raghavan's Proposition 4.2, write \(L=\log(2/\alpha)\). Look for a translate on which density increases by a factor \(\sigma\ge1+2^{-12}\), with the proposition's radius guarantee and at most \(O(L^3)\) extra frequencies. Allow different supports and both sifted endpoints to change. Try genuine caps, including randomized translates of progression-free fibres, and then repeat after restriction, where the ambient region is already a Bohr set. Record added rank, relative radius, and actual gain for every stage. A family forcing added rank divided by \(L^3\) to diverge for every eligible choice and gain at those radii would refute this route. Proving the improvement uniformly at all necessary stages gives \(\log N=O(L^5\log L)\) by Raghavan's iteration, an upper power of \(1/5\) with the log-log correction. The finite experiment changes no upper exponent. [Raghavan, Proposition 4.2 and iteration](https://arxiv.org/html/2603.27045v3#S4) · [Scope of earlier tests](Upper-bound-findings-and-open-step.md)

## A test of actual density increases

**COMPUTED.** On the 770 normalized maximum sets modulo 53, search for an arithmetic progression of length 17 on which the density rises by a factor of at least 3/2. This requires six occupied sites. For each set first restrict directions to the ones preserving at least 90% of the peak excess of H above its mean. Explicitly, the filter is 10·53·H(d) ≥ 9·53·max H + 11⁴, with the maximum over nonzero shifts and the mean over all shifts. Search every translate. Then repeat with all nonzero directions. With the filter 660 sets pass. All 770 pass without it, each with at least seven occupied sites.

**LEAN-CHECKED.** For the maximum set {0,1,3,4,11,14,31,33,36,37,40}, the filter retains exactly the two directions ±3. Every 17-site progression in either direction has at most five occupied sites. The progression starting at 40 with step 10 contains seven. This example certifies failure of a specific numerical selection rule. The proof in Raghavan's paper has other choices of witnesses and windows. [Lean certificate](SmoothedShiftPeak.lean) · [Full enumeration](../work/phase21_raw_shift_pilot.py)

## A test at the square-root scale

**IDEA.** Measure the total loss in usable length along a chain of actual nested arithmetic progressions. At a step with current density α and next density σα, put L = log(2/α) and L′ = L − log σ. Seek a gain bounded away from one with log(length before / length after) at most a universal constant times L² − (L′)². This allows costly steps if the gain pays for them. If such steps always exist for progression-free inputs until the remaining length has logarithm at most a constant times the remaining L², summing the inequalities gives log N = O(L²). This would match the lower-bound power. Expressed as a uniform single-step statement on ordinary progressions this is a strong conjecture. The same accounting could instead be proved for a family of nested structured regions, provided the terminal estimate and the cost of passing between regions are included.
