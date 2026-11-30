# A rounded finite-field consequence of the shifted planar tile

**LEAN-CHECKED.** Set \(\theta=4823/18432+(43/768)\log(43/24)\). For every integer \(m\ge1\), there exists a set \(D\subseteq(\mathbb Z/m\mathbb Z)^2\) with at least \(\lceil m^2\theta\rceil\) elements and a real-valued height \(H\) satisfying
\[
  H(x)+H(z)>2H(y)
  \quad\text{whenever }x,y,z\in D,\quad x+z=2y,\quad x\ne z .
\]
For each fixed modulus, exhaustion gives a measurable admissible tile of area strictly greater than \((\lceil m^2\theta\rceil-1)/m^2\). Averaging over all translations of the embedded grid gives the claimed number of letters. The bounded height of that particular tile supplies the strict inequality because different letters have distinct physical representatives. [Lean statement and proof](ShiftedCutAlphabet.lean) · [Kernel transcript](../work/phase19_shifted_alphabet_lean.log)

**PROVED ON PAPER.** For every fixed odd prime \(p\), put \(b_p=\lceil p^2\theta\rceil\). In dimension \(n\),
\[
 r_3(\mathbb F_p^n)\gg_p b_p^{\,n/2}/\sqrt n,
 \qquad
 \liminf_{n\to\infty}\frac{r_3(\mathbb F_p^n)^{1/n}}{p}
 \ge \frac{\sqrt{b_p}}p\ge\sqrt\theta .
\]
Restrict the alphabet to exactly \(b_p\) letters. Number its distinct height levels increasingly starting at zero, then assign weight \(2^j-1\) to level \(j\). In a nonconstant row the rank of at least one endpoint exceeds the middle rank, so the sum of endpoint weights exceeds twice the middle weight by at least one. In odd characteristic every other row consists of one repeated letter. Write \(U=2^{b_p-1}-1\). For \(k\) independent uniform letters, the total integer weight has standard deviation at most \(U\sqrt{k}/2\). An interval of length \(2U\sqrt{k}\) contains at least three quarters of the words by Chebyshev. A single weight level in that interval contains at least \(3b_p^k/[4(1+\lfloor2U\sqrt k\rfloor)]\) words and is progression-free, since all rows have nonnegative gain in every coordinate. This proves the bound for \(n=2k\). Appending a fixed coordinate gives the odd case. The constant implicit in \(\gg_p\) can depend on \(p\). Hunter's Theorem 2 gives the earlier rounded baseline \(\lceil(7/24)p^2\rceil\). [Prior rounded-block proof](Critical-cut-finite-field-corollary.md) · [Hunter, Theorem 2](https://arxiv.org/pdf/2401.16106v3#page=10)

**COMPUTED.** The shifted factor satisfies \(0.54250770876242<\sqrt\theta<0.54250770876243\). Relative to the previous critical-cut area, the rounded alphabet size increases exactly at \(p=17,43,47\) and all primes \(p\ge53\). For example, it rises from 85 to 86 at 17, and both constructions give 248 at 29. The certificate brackets both logarithmic areas using their Lean inequalities, rounds through modulus 53, and checks that the area difference exceeds \(1/54^2\). These statements compare lower bounds furnished by the two areas. [Exact checker](../work/phase19_shifted_finite_field.py) · [Transcript](../work/phase19_shifted_finite_field.log)
