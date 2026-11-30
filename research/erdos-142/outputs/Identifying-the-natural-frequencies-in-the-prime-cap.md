# Identifying the natural frequencies in the whole-cell prime cap

**PROVED ON PAPER.** The robust tags in the whole-cell construction can be chosen so that their maximum normalized nontrivial Fourier amplitude is \(O(M^{-c})\) for some absolute \(c>0\). In the final prime-cycle cap the Fourier magnitudes above \(1/(2m)\) are then precisely the \(4m^3\) first-order modes
\[
 \{\pm128^j,\ \pm2\cdot128^j:0\le j<m^3\}.
\]
Their magnitudes are \((1+o(1))/m\); all other nontrivial magnitudes are \(o(1/m)\). An unknown affine rotation transports the list. Independent uniform samples from the cap recover it without supplying the radix or the rotation. The proof uses the quantitative one-step estimates in the proof of Bennett–Bohman's Lemma 5.1, followed by a sixth-moment estimate. [Earlier construction and transfer](Filling-whole-tag-cells-in-a-prime-cap.md) · [Bennett–Bohman, §5](https://arxiv.org/pdf/1308.3732#page=20)

## Prescribed small sets in the greedy process

**PROVED ON PAPER.** Use the exactly regular 3-graph from the earlier proof, with \(D\asymp M\), \(N\asymp M^2\), and the common-neighbor and degree hypotheses there. Let \(i=\lfloor c_0N\sqrt{\log N/D}\rfloor\), with \(c_0>0\) chosen sufficiently small as in that proof, and \(p=i/N\). For \(1\le j\le 6\), every fixed \(j\)-site set \(J\) that contains no hyperedge satisfies, uniformly,
\[
 \mathbb P(J\subset I(i))=p^j(1+O(M^{-c_1}))
 \tag{1}
\]
for some \(c_1>0\). The result as stated in Lemma 5.1 has an \(o(1)\) error. Here are the details for retaining a power from its proof.

Fix a permutation and distinct specified selection times \(i_1<\dots<i_j\le i\). In the notation of that proof let \(\Delta=\sqrt D/N\), \(t_n=n\Delta\), \(q(t)=\exp(-t^2)\). At each of the at most six prescribed times their first conditional-probability estimate is \(1/[Nq(t_{n-1})(1\pm D^{-\delta/2})]\), up to an exponentially small additive error, with fixed \(\delta>0\). At the other times, with \(l\le6\) sites still awaiting selection, their estimate is \(1-2l\Delta t+O(D^{1/2-\delta/4}/N)\). The probability of triggering the stopping time is exponentially small in a power of \(N\) and is negligible even against \(N^{-6}\). These are the estimates before the relative errors are abbreviated to \(o(1)\) in the paper. [Conditional probabilities, pp. 20–21](https://arxiv.org/pdf/1308.3732#page=21)

Since \(t_i=O(\sqrt{\log N})\), the sum of the additive errors over the ordinary steps is \(O(D^{-\delta/4}\sqrt{\log N})\). Taking logarithms of the ordinary factors costs a further \(O(\Delta(\log N)^{3/2})\), by the sum of the squares of their main decrements. The difference between the accumulated main decrement and \(\sum_{k=1}^j t_{i_k-1}^2\) is \(O_j(\Delta\sqrt{\log N})\): the linear Riemann sum for \(2t\) on a mesh of width \(\Delta\) has that error, and omitting the at most \(j\) selection times costs the same order. The factors \(1/q(t_{i_k-1})\) cancel the corresponding exponentials. The specified schedule therefore has probability \(N^{-j}(1+O(M^{-c_1}))\) uniformly, decreasing \(c_1\) if necessary. Summing over \((i)_j\) orderings of distinct times proves (1), since \((i)_j/i^j=1+O_j(1/i)\). All power savings here use fixed uniformity 3, fixed \(\epsilon=1/10\) in the regular hypergraph hypotheses, and \(i<i_{\max}\).

## Why use six Fourier factors?

**PROVED ON PAPER.** The fourth additive moment includes diagonal pairs whose contribution is only logarithmically smaller than its main term. At order six the diagonal has a polynomial saving.

In the construction of the preliminary set \(X\), also require \(|X|=\theta M+O(M^{2/3})\) and that the number of *ordered*, six-distinct-site solutions in \(X\) to
\[
 x_1+x_2+x_3=y_1+y_2+y_3
\]
be \(\theta^6 M^5+O(M^{29/6})\). Both extra requirements hold with probability tending to one. Indeed tuples with intersecting bit neighborhoods account for \(O(M^4)\), since a fixed difference constraint between two positions is independent of the six-place equation. At every remaining tuple all six membership events are independent. Changing a single input bit affects \(O(M^4)\) tuples, giving a bounded-differences tail at tolerance \(M^{29/6}\). Fix such an \(X\) together with the earlier requirements.

In the designated copy let \(U=I(i)\cap X\), still random, and \(Z=1_U/(\theta p)\). Write \(E_3(U)\) for the count of all ordered three-sum equalities in \(U\). The six-distinct tuples have expected contribution at most \(p^6(1+O(M^{-c_1}))(\theta^6 M^5+O(M^{29/6}))\): illegal tuples contribute zero and (1) treats the rest. For a tuple with \(j\le5\) distinct values for which the reduced equation has a nonzero coefficient, there are \(O(M^{j-1})\) possibilities for each equality pattern, each selected with probability at most \(2p^j\). Relative to \(p^6M^5\) this costs \(O((pM)^{-1})\) in total. If all coefficients cancel, the two triples are equal as multisets; such tuples use at most three sites and cost \(O((pM)^3)\) in expectation. Their relative cost is \(O(1/(p^3M^2))=O(M^{-1/2})\).

Fourier orthogonality gives \(\sum_k|\widehat Z(k)|^6=E_3(U)/[(\theta p)^6M^5]\). Its expectation is at most \(1+O(M^{-c_2})\) for some \(c_2>0\). By (1) for singletons and the size estimate on \(X\), \(\mathbb E\widehat Z(0)=1+O(M^{-c_2})\) after decreasing \(c_2\). Jensen gives \(\mathbb E|\widehat Z(0)|^6\ge1-O(M^{-c_2})\). Subtracting and applying Markov's inequality yields
\[
 \max_{k\ne0}|\widehat Z(k)|\le M^{-c_2/12}
\]
with probability \(1-O(M^{-c_2/2})\). On the simultaneous size and four-site energy events proved in the earlier note, \(\widehat Z(0)=1+o(1)\), so normalization gives the asserted polynomial Fourier decay for \(U\), together with every previously required property.

## Transfer and blind recovery

**PROVED ON PAPER.** In the continuous whole-cell mask, \(\widehat W(k)=\operatorname{sinc}(\pi k/M)\widehat{\mu_U}(k\bmod M)\). Thus all nontrivial amplitudes are \(O(M^{-c})\), including the zero amplitudes at nonzero multiples of \(M\). For \(|k|_P\le P^{1/3}\), sampling on the grid changes the normalized coefficient by \(O((M+|k|_P)/P)\): the variation of \(We^{-2\pi ikx}\) is at most \(2M+2\pi |k|\int W\), and the normalizing grid mean is \(1+O(M/P)\). For \(|k|_P>P^{1/3}\), discrete summation by parts gives \(O(M/P^{1/3})\). Hence \(\sup_{k\ne0}|\widehat W_P(k)|=O(M^{-c})\), reducing \(c\) if needed.

Use the simultaneous estimates from the whole-cell construction. After deterministic normalizations all site-rounding and tag-filter Fourier errors are \(o(1/m)\), uniformly over all frequencies. The low-word terms \(\xi+\lambda k\) are distinct, and all high-mask contributions at any target have total modulus \(O(e^{-6m^2})\). A low-word term with \(k\ne0\) has size \(O(M^{-c})=o(1/m)\). At \(k=0\) the coefficient is exactly the corresponding coefficient of the unrounded natural product. Its first-order terms have coefficient \(-1/m\), while every other nonconstant term has magnitude at most \(m^{-2}\). The final mass normalizations are \(1+o(1)\). This proves the stated separation.

After an arbitrary hidden affine change of variables, take independent uniform samples from the final cap. At sample size \(O(m^2(\log P+\log(1/\varepsilon)))\), Hoeffding's inequality for the real and imaginary Fourier components gives simultaneous error at most \(1/(8m)\) with probability at least \(1-\varepsilon\). Thresholding empirical magnitudes at \(1/(2m)\) therefore recovers exactly the transported union of the \(4m^3\) first-order modes, for sufficiently large \(m\). If \(m\) is hidden, use one half the maximum empirical magnitude on nonzero frequencies and the same separation. The output is an unordered frequency set, with no arithmetic search over embeddings and no bound here on the time needed to scan \(P\) frequencies. It certifies the spectrum of this constructed family and supplies no such separation for arbitrary progression-free sets.
