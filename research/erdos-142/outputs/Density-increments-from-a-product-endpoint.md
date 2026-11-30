# A density increment when one endpoint has product structure

**PROVED ON PAPER.** Consider a finite abelian group \(G\), including a prime cyclic group. All group averages use Haar probability. Let \(A\subset G\) have density \(\alpha>0\), write \(f=1_A/\alpha\), and let \(R_f(t)=\mathbb E_x f(x)f(x+t)\). The endpoint law considered below can have arbitrarily many frequency coordinates. If its self-correlation detects a fixed excess in \(R_f\), a translate of a regular Bohr set raises the density of the **original** \(A\). Its rank depends on the combined size of the coordinate fluctuations and on \(\log(1/\alpha)\). It can be much smaller than the number of coordinates. No product or progression hypothesis is needed on \(A\).

## Statement

Let \(\chi_1,\ldots,\chi_d:G\to\mathbb T\) be angle-valued characters, with \(\mathbb T=\mathbb R/(2\pi\mathbb Z)\). For each \(i\) take a nonnegative real trigonometric polynomial \(b_i\) of mean one on the circle and degree \(D_i\ge1\). Assume there is no nonzero relation \(\sum n_i\chi_i=0\) with all \(|n_i|\le2D_i\). The function \(P(x)=\prod_i b_i(\chi_i(x))\) is then a probability density on \(G\). Write

\[
 h_i(z)=\int b_i(y)b_i(y+z)\,dy,\qquad
 q_i=1-\min_z h_i(z),\qquad Q=\sum_i q_i ,
\]

with normalized circle integrals. Let \(S=\langle R_f,R_P\rangle\). Suppose \(S>0\) and choose \(0<\varepsilon\le 1/4\). One can use any integer

\[
 r\ \ge\ ( \mathrm e-1)Q + \log\!\frac{1}{\varepsilon S\alpha}+1 .
\]

There are at most \(r\) of the original frequencies and a regular Bohr set cut out by them on which some translate has density at least \((1-2\varepsilon)S\alpha\). More precisely, for some selected set \(J\) of size at most \(r\), this holds on every symmetric nonempty neighborhood \(V\) with

\[
 |\chi_j(t)|_{\mathbb T}\le \frac{\sqrt{2\varepsilon}}{\max(1,\sum_{i\in J} D_i)}
 \quad (j\in J,\ t\in V).
\]

Here the norm is shortest angular distance. A regular common chord radius of order \(\sqrt\varepsilon/\max(1,\sum_{i\in J}D_i)\) can be chosen by regularizing between half the admissible radius and the full radius. Extra parent frequencies may be imposed and the radius decreased. For \(S\ge1+\epsilon\), \(0<\epsilon\le1\), one may take \(\varepsilon=\epsilon/8\), giving a relative gain of at least \(1+\epsilon/2\).

## Proof by sampling coordinate factors

**PROVED ON PAPER.** Bounded-word independence makes the Fourier expansion of \(P\) unique. Its coefficient at \(\sum n_i\chi_i\) is \(\prod_i\widehat b_i(n_i)\). Squaring the absolute values and inverting gives the exact identity \(R_P(t)=\prod_i h_i(\chi_i(t))\). Every coordinate with \(q_i>0\) has a decomposition \(h_i=(1-q_i)+q_i g_i\), where \(g_i\ge0\) has mean one and degree at most \(D_i\). Coordinates with \(q_i=0\) have \(h_i=1\). Take independent Bernoulli choices with probabilities \(q_i\). If \(J\) is the set chosen and \(K_J=\prod_{i\in J} g_i(\chi_i)\), then \(\mathbb E_J K_J=R_P\). Each \(K_J\) has mean one by the same independence of characters.

Since \(R_f\le1/\alpha\), each \(\langle R_f,K_J\rangle\le1/\alpha\). Also \(\mathbb E_J \exp(|J|)=\prod_i(1+(\mathrm e-1)q_i)\le\exp((\mathrm e-1)Q)\). The contribution of outcomes with \(|J|>r\) to the expected correlation is at most \(\varepsilon S\). Consequently some \(|J|\le r\) has \(\langle R_f,K_J\rangle\ge(1-\varepsilon)S\).

Each selected \(g_i\) has nonnegative Fourier coefficients. Its constant coefficient is one and its other coefficients are \(|\widehat b_i(n)|^2/q_i\). Thus both \(K_J\) and \(R_f\) have nonnegative Fourier coefficients. All frequencies of \(K_J\) have an expression in the selected characters with sum of absolute coefficients at most \(D_J=\sum_{i\in J}D_i\). On the indicated symmetric \(V\), the real Fourier coefficient of its normalized uniform measure at each such frequency is at least \(1-(D_Jh)^2/2\ge1-\varepsilon\), where \(h\) is the angular cutoff. This follows from \(\cos z\ge1-z^2/2\) and the triangle inequality for angular distance. Parseval gives
\[
 (1-\varepsilon)^2 S\le \langle R_f,\mu_V*K_J\rangle
            \le \|f*\mu_V\|_\infty .
\]
The upper bound follows by writing \(R_f\) as the correlation of two copies of \(f\), using \(K_J\ge0\) and \(\mathbb E f=\mathbb E K_J=1\). Multiplication by \(\alpha\) proves the density gain. The averaging step used to choose \(J\) also has a [Lean verification](SparseFrequencySelection.lean).

## How large is the rank?

**PROVED ON PAPER.** If all \(D_i\le D\) then \(Q\le 8D\,\operatorname{Ent}(P)\), where \(\operatorname{Ent}(P)=\mathbb E P\log P\). Indeed \(q_i\le2\sum_{a=1}^{D_i}|\widehat b_i(a)|^2\). For a fixed positive harmonic \(a\), the characters \(a\chi_i\) over indices with \(D_i\ge a\) are dissociated. Their \(P\)-biases are exactly \(\widehat b_i(a)\), up to Fourier sign conventions. For any dissociated characters \(\lambda_i\) with biases of moduli \(s_i\) under \(P\), take a Riesz product of the factors \(1+(s_i/2)\cos(\lambda_i-\theta_i)\), with phases chosen to make the \(P\)-mean of each cosine equal to \(s_i\). Its Haar mean is one. Its expected logarithm under \(P\) is at most \(\operatorname{Ent}(P)\) by relative entropy, and at least \(\sum s_i^2/4\) by \(\log(1+x)\ge x-x^2\) for \(|x|\le1/2\). Summing over \(a\) gives the claim.

There is a second rank bound independent of \(\alpha\). Write \(V_i=2\sum_{a=1}^{D_i}|\widehat b_i(a)|^2\). Fourier positivity gives \(g_i\le g_i(0)=1+V_i/q_i\) whenever \(q_i>0\); \(q_i=0\) implies \(V_i=0\). Since \(R_f\ge0\) has mean one, the discarded correlation at \(|J|>r\) is at most
\[
 e^{-r}\,\mathbb E_J\prod_{i\in J}\mathrm e(1+V_i/q_i)
 \ \le\ \exp[-r+(\mathrm e-1)Q+\mathrm e\sum_i V_i].
\]
Thus \(r\ge(\mathrm e-1)Q+\mathrm e\sum_i V_i+\log(1/(\varepsilon S))+1\) also suffices. The entropy proof above gives \(Q\le\sum_i V_i\le8D\,\operatorname{Ent}(P)\). For bounded degree, an endpoint law of entropy \(O(u^2)\) yields rank \(O_\epsilon(u^2+1)\) and inverse-polynomial radius for a fixed excess \(S\ge1+\epsilon\), at **any** density of the original set. The global sifting lemma allows endpoints with genuine dependence between coordinates.

**PROVED ON PAPER.** The conclusion also applies to an actual endpoint density \(b\) that approximates such a product after convolution with \(f\). The exact error to compare is

\[
 d_f(b,P)^2=\|f*(b-P)\|_2^2
   =\sum_{\xi}|\widehat f(\xi)|^2|\widehat b(\xi)-\widehat P(\xi)|^2 .
\]

If \(E_b=\langle R_f,R_b\rangle=\|f*b\|_2^2\), then \(S^{1/2}\ge E_b^{1/2}-d_f(b,P)\). In particular, no pointwise product approximation is required. For different sifted endpoints \(b,c\), the centered Cauchy–Schwarz inequality gives

\[
 |\langle R_f,b\circ c\rangle-1|
   \le\sqrt{(E_b-1)(E_c-1)}.
\]

Thus a fixed excess in the cross count with bounded \(E_c\) forces a fixed excess at \(b\). A product approximation in the displayed norm at this one endpoint suffices for the direct density gain. The general sifting lemma does not supply that approximation. The global statement uses absolute densities. A local iteration would also require control relative to its parent Bohr set, including any loss in radius. [Raghavan, sifting and the integer iteration](https://arxiv.org/html/2603.27045v3#S4) · [Earlier cyclic endpoint model](Cyclic-endpoint-model-with-a-progression-deficit.md)
