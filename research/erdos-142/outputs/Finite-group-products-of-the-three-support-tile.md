# Progression-free sets in powers of odd cyclic groups

**LEAN-CHECKED.** Let \(\theta_W\) be the exact rational area of the certified three-support window and write \(b=\lceil m^2\theta_W\rceil\). For every positive odd modulus \(m\), every \(k\ge0\) and every positive integer \(r\) with \(k\le r^2\), there is a three-term-progression-free set \(S\subseteq(\mathbb Z/m\mathbb Z)^{2k}\) satisfying
\[
                 3b^k\le 4\bigl(2^{b+1}r+1\bigr)|S|.
\]
In Lean the coordinates come in \(k\) pairs. The proof works for composite odd \(m\) as well as odd primes and includes all finite \(k\). Take \(r=\lfloor\sqrt{k}\rfloor+1\) to obtain \(|S|\gg_m b^k/\sqrt{k}\) for \(k\ge1\). [Exact finite theorem](ThreeSupportFiniteGroups.lean) · [Window area](ThreeSupportWindow.lean) · [Clean build and independent scope check](../work/phase25_finite_groups_clean.log)

**LEAN-CHECKED.** Averaging translates of the \(m\times m\) grid yields at least \(b\) letters whose distinct-endpoint rows give a strict gain in the real height. Keep exactly \(b\) letters. For a letter \(x\), let \(r_x\) count the retained letters with strictly smaller height; use the positive integer weight \(w(x)=2^{r_x}\). In a nontrivial row one endpoint has strictly larger rank than the middle. Its weight is at least twice the middle's weight, and the other endpoint has positive weight. Thus every level of total weight in a word of length \(k\) is progression-free. [Grid extraction](PlanarFiniteAlphabet.lean) · [Rounding the height](FiniteHeightRounding.lean) · [Level-set theorem](FiniteHeightProduct.lean)

**LEAN-CHECKED.** A finite second-moment calculation shows that at least three quarters of all words occupy a band of at most \(2Ur+1\) levels, where \(U=2^b\) bounds a single weight. Pigeonholing in just that band gives the displayed estimate. [Variance and counting](FiniteHeightConcentration.lean)

**PROVED ON PAPER.** For odd primes \(p\), apply this with \(m=p\); for odd dimension append a zero coordinate. Taking \(n\)th roots gives
\[
 \liminf_{n\to\infty}\frac{r_3(\mathbb F_p^n)^{1/n}}p
       \ge \frac{\sqrt{\lceil p^2\theta_W\rceil}}p\ge\sqrt{\theta_W}.
\]
As an illustration, the guaranteed alphabet size is 250 at \(p=29\). The bound from the published construction's area alone gives \(\lceil29^2(7/24)\rceil=246\). A separate optimization of finite alphabets can do better than either area guarantee. The finite inequality above is kernel-checked; the displayed limiting statement follows by taking roots. The finite-field transfer and the use of non-midpoint-reducible alphabets are prior techniques. [Elsholtz, Proske and Sauermann](https://arxiv.org/abs/2401.12802) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

