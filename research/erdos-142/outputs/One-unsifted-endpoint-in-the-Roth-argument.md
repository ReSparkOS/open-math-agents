# What happens if one endpoint in the sifting argument is fixed?

**PROVED ON PAPER.** In Raghavan's Lemma 3.3 one cannot in general insist that either endpoint set remain equal to the original progression-free set \(A\). There are examples for which *both* endpoint sets must be singletons. They still have density of order \(\alpha^2\); this leaves room for a different argument which only needs one endpoint to have density at least \(\alpha^C\) for some constant \(C\). [Raghavan, Lemma 3.3](https://arxiv.org/html/2603.27045v3#S3)

Here the difference correlation \(R_A(g)=|G|\,|A\cap(A+g)|/|A|^2\) has group mean one. Lemma 3.3 starts from \(\|R_A\|_p\ge9/8\) and produces a level \(\sigma\ge9/8\) such that at least \(127/128\) of the differences of a uniform independent pair in \(A_1\times A_2\) lie in \(S_\sigma=\{g:R_A(g)\ge(127/128)\sigma\}\). There are also two self-correlation bounds relative to \(\sigma\).

Take any finite field of odd order \(q\), the additive group \(G=\mathbb F_q^2\), and the graph \(A=\{(x,x^2):x\in\mathbb F_q\}\). It is progression-free. For every nonzero horizontal difference \(u\), the vertical difference \(v=(x+u)^2-x^2\) determines \(x\) uniquely. Thus \(R_A(0)=q\), \(R_A(u,v)=1\) for \(u\ne0\), and \(R_A(0,v)=0\) for \(v\ne0\). In particular \(\|R_A\|_3^3=q+1-1/q\), so the norm hypothesis holds. For every \(\sigma\in[9/8,q]\), \(S_\sigma=\{0\}\). But independent uniforms from two nonempty sets satisfy
\[
 \Pr(X-Y=0)=\frac{|A_1\cap A_2|}{|A_1||A_2|}
 \le\frac{1}{\max(|A_1|,|A_2|)}.
\]
To exceed \(1/2\) both sets must consist of the same single point. Conversely coincident singletons work at \(\sigma=q\), including both energy bounds. The original density is \(\alpha=1/q\); the only available endpoint density is \(\alpha^2\).

The same obstruction already occurs in a cyclic group of prime order. **COMPUTED.** In \(\mathbb Z/31\) the six residues \(\{0,1,3,8,12,18\}\) have exactly one ordered representation of every nonzero difference. Hence the nonzero values of \(R_A\) all equal \(31/36\), the value at zero is \(31/6\), and \(\|R_A\|_3^3\ge (31/6)^3/31>(9/8)^3\). This verifies the same forced-singleton conclusion without a product group. [Exact verifier](../work/phase18_one_sided_sifting.py)

## The exponent to improve

**PROVED ON PAPER (published preprint).** Raghavan's v3 Theorem 1.4 gives a density upper bound \(\exp[-\Omega((\log N/\log\log N)^{1/6})]\) for integer progression-free sets. The abstract states a weaker log-log correction. The inequality at the end of the proof is \(\log N=O(L^6\log L)\), \(L=\log(2/\alpha)\), which gives the theorem's stated exponent. Theorem 1.5 gives the \(1/5\) exponent in the finite-field model at fixed odd prime. Both endpoint energies in Lemma 3.3 are bounded relative to \(\sigma\); the proof of Proposition 3.1 consequently needs only constant convolution power. Proposition 4.2 adds \(O(L^4)\) frequencies per integer density increment and links the radius loss to the density gain. This explains why an absolute smoothing obstruction in the older proof leaves the newer one intact. [Theorems 1.4–1.5 and Proposition 4.2](https://arxiv.org/html/2603.27045v3) · [Absolute-error example](How-smoothing-can-hide-a-progressions-obstruction.md)

**IDEA.** A stronger sifting conclusion worth testing would allow both endpoint sets to change and require one endpoint density to be at least \(\alpha^C\), while keeping the two energy bounds relative to the same \(\sigma\). The examples above force \(C\ge2\) on the parabola family. They leave the existence of such a fixed \(C\) open, as well as its integer localization.

A separate November 29 review draft by Berke Can Kıral claims removal of the iterated-logarithmic loss while retaining power \(1/6\). This is a claim in that draft; the results proved here do not depend on it. [Draft and version](https://doi.org/10.5281/zenodo.24643030)

