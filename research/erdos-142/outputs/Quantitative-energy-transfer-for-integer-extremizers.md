# Quantitative energy transfer for integer extremizers

**PROVED ON PAPER.** Put \(u=\log(N/r_3(N))\). For every sufficiently large \(N\) there are a prime \(2N<P<4N\) and a progression-free \(C\subset\mathbb F_P\), of density \(\alpha\), with
\[
  u\le\log(1/\alpha)\le u+O(\sqrt u),\qquad
  1\le\frac{P E(C)}{|C|^4}\le 1+O(u^{-1/2}).
  \tag{1}
\]
Here \(E(C)\) counts ordered solutions to \(x+y=z+w\); all logarithms are natural. More generally, a parameter \(L\) in the range \(C_0\sqrt u\le L\le u/10\) gives an added deficit \(O(L)\) and energy excess \(O(1/L)\). For example \(L=u/\log u\) preserves the leading logarithmic deficit and gives excess \(O(\log u/u)\). The same construction excludes defects \(0,\pm1\) except for constant rows. For the two successive full-cell lifts used here, the energy excess is also \(\Omega(1/L)\).

The input from the random-greedy process is the uniform quantitative estimate for prescribed sets of at most four sites. The two-lift construction and its grid and Fourier estimates are proved in the preceding note. [Quantitative prescribed-set estimate](Identifying-the-natural-frequencies-in-the-prime-cap.md) · [Two-lift construction](Progression-free-sets-with-asymptotically-minimal-energy.md) · [Bennett–Bohman, proof of Lemma 5.1](https://arxiv.org/pdf/1308.3732#page=20)

## Energy of the initial robust tags

Write \(m\) for the initial tag prime, \(p\asymp\sqrt{\log m/m}\) for the greedy selection proportion, and \(\theta>0\) for the fixed retention probability before the greedy step. In the stationary hard-core set \(X\) of the tag construction, require also
\[
 |X|=\theta m+O(m^{2/3}),\qquad
 \#\{x+y=z+w\text{ in }X^4\text{ on four distinct sites}\}
       =\theta^4m^3+O(m^{17/6}).
\]
Both conditions hold with probability tending to one. Overlapping bit neighborhoods of any two distinct coordinates force their difference into a fixed finite set, accounting for \(O(m^2)\) ambient quadruples. The other four-site probabilities equal \(\theta^4\). Changing a single input bit changes \(O(m^2)\) quadruples and \(O(1)\) sites, giving the claimed tolerances by bounded differences. Choose \(X\) satisfying these and the regularization prerequisites. [Hard-core construction](Filling-whole-tag-cells-in-a-prime-cap.md)

Let \(U\) be the selected tags in one designated copy and \(Z=1_U/(\theta p)\). A legal prescribed \(j\)-site set, \(1\le j\le4\), is selected with probability \(p^j(1+O(m^{-c}))\) for some fixed \(c>0\); an illegal set has probability zero. The first two marginals therefore give \(\mathbb E\widehat Z(0)=1+O(m^{-c'})\) and \(\mathbb E|\widehat Z(0)-1|^2=O(m^{-c'})\) for some \(c'>0\). In the second estimate the singleton diagonal costs \(O((mp)^{-1})\).

The expected number of selected four-distinct additive quadruples is at most \(p^4(1+O(m^{-c}))(\theta^4m^3+O(m^{17/6}))\). A progression-free set has exactly \(2|U|^2-|U|\) remaining additive quadruples, of expectation \(O((mp)^2)\). Dividing by \((\theta p)^4m^3\) yields
\[
 \mathbb E\sum_\xi|\widehat Z(\xi)|^4
       \le 1+O(m^{-c''})+O((mp^2)^{-1})
       =1+O(1/\log m).
\]
Jensen gives \(\mathbb E|\widehat Z(0)|^4\ge1-O(m^{-c'})\); subtract it before applying Markov to the nonnegative nonzero-frequency sum. Together with the size second moment this gives one robust \(U\) with \(h=|U|\asymp\sqrt{m\log m}\) and
\[
 \Delta(U):=\sum_{\xi\ne0}|\widehat{\nu_U}(\xi)|^4
      =mE(U)/h^4-1\ll 1/\log m,\qquad \nu_U=m1_U/h .
 \tag{2}
\]
For instance, multiply the expected nonzero-frequency bound by four and intersect with \(1/2\le\widehat Z(0)\le2\). The first event has probability at least \(3/4\) and the second has probability tending to one.

## A quantitative lifting estimate

For a lift from \(h\) tags on prime \(m\) to an ambient prime \(Q\), let \(s\) be the density of the short cap inside each cell, \(W\) the normalized cell mask, and \(F=m1_C/(hs)\). Use the independent restricted affine maps from the two-lift proof, which ensure robustness. Its grid comparison and fourth-moment bound give
\[
\begin{split}
 |\widehat W(0)-1|&\ll m/Q,\\
 \sum_{\xi\ne0}|\widehat W(\xi)|^4&\le\Delta(U)+O(m^4/(h^3Q)+m/Q),\\
 \mathbb E\sum_\xi|\widehat{F-W}(\xi)|^4
 &\ll D:=m/(h^3s)+m^2/(Qh^3s^5)+m^2/(Qh^2s^2).
\end{split}
\]
All normalizations use Haar probability. Independently of the fourth-moment calculation, the variance estimate at frequency zero is \(\mathbb E|\widehat{F-W}(0)|^2\ll m/(hQs)\). Markov and Chebyshev give a common realization with fourth-power sum \(O(D)\) and size error \(O(\sqrt{m/(hQs)}+m/Q)\) from mean one, by choosing constants so each exceptional probability is at most \(1/4\). In particular whenever these size errors are \(o(1)\), the actual density is \((1+o(1))sh/m\). Applying \(|v+w|^4\le8(|v|^4+|w|^4)\) on the nonzero frequencies and dividing by \(\widehat F(0)^4\) gives
\[
 \Delta(C)\ll\Delta(U)+m^4/(h^3Q)+m/Q+D.                       \tag{3}
\]
Normalizing only the nonzero-frequency sum in (3) avoids introducing an additive error from the fourth power of the constant coefficient.

## Choice of the three primes

Embed an extremizer on \([0,N)\) into \(2N<P<4N\). Its seed density is \(\sigma=e^{-t}\) with \(t=u+O(1)\), \(t\to\infty\) and \(t=O(\sqrt{\log P})\), by Roth and Behrend. By Bertrand choose primes \(M\in[e^t,2e^t]\) and \(m\in[e^L,2e^L]\). Take \(C_0\) large enough in the stated range for \(L\).

1. At ambient prime \(M\) use (2) on the tag modulus \(m\), and restrict a Behrend-scale cap to a short interval as in the robust lift. Its resulting density \(s_1=e^{-v}\) satisfies \(v\le C_1\sqrt t\), so \(L\ge2v\). In (3) the first term of \(D\) is \(O(e^{v-L/2}L^{-3/2})=O(L^{-3/2})\). The other terms of \(D\) and the grid errors are \(\exp(-\Omega(t))\), since \(L\le u/10\) and \(v=O(\sqrt t)\). The size error tends to zero. The intermediate tags \(V\subset\mathbb F_M\) thus satisfy \(\Delta(V)=O(1/L)\), and their density is \(\rho\asymp e^{-v-L/2}\sqrt L\).
2. At ambient prime \(P\) use those \(M\rho\) tags and the embedded extremizer restricted to a fixed short interval by averaging. Its density \(s_2\asymp e^{-t}\). The first term of \(D\) is \(O(e^{-t+3v+3L/2})=\exp(-\Omega(t))\); the remaining terms of \(D\), the grid errors and the squared size error are \(P^{-1+o(1)}\), since \(t=O(\sqrt{\log P})\). Thus \(\Delta(C)=O(1/L)\) and \(\alpha\asymp e^{-t-v-L/2}\sqrt L\).

These estimates give the upper deficit in (1), or \(u+O(L)\) for the general choice. An interval of length \(N\) in \(\mathbb F_P\) contains at least \(\alpha N\) cap points on average over translates. This gives the lower deficit \(u\).

## Why the rate persists through the second lift

Every point of \(C/P\) in circle coordinates belongs to one of the \(h\) root cells enlarged on the right by \(1/M\). Indeed its final tag is a site in one of those cells at resolution \(M\). Assign each point to one such arc of length at most \(1/m+1/M\). By Cauchy–Schwarz at least \(1/h\) of all ordered pairs in \(C^2\) have the same assigned arc. Their differences belong to a window \(D_0\) around zero with Haar proportion \(d_0\le2/m+2/M+O(1/P)\). Write \(R(d)=P|C\cap(C-d)|/|C|^2\). Then
\[
 \mathbb E(1_{D_0}R)\ge1/h,\qquad
 \Delta(C)=\mathbb E(R-1)^2
   \ge (1/h-d_0)^2/d_0\gg m/h^2\asymp1/L,
\]
where \(1/h>d_0\) for large \(m\). This lower bound allows arbitrary choices of the cap copies and of the subsets kept in each of these arcs. It depends on the inherited locations of the root cells. Other constructions may have smaller excess.
