# A rank saving when the relevant frequencies use few generators

**PROVED ON PAPER, conditional rank improvement.** Fix an integer \(h\ge1\). At the final Fourier step of Raghavan's integer density increment, set \(u=\log(2/\alpha)\), where \(\alpha\) is the current relative density. There is a three-way alternative. One can preserve the required smoothed count with \(O_h(u^{4-2/(h+1)})\) new frequencies, one can obtain the required density increment directly with that many, or an explicitly specified weighted Fourier sum on frequencies requiring more than \(h\) generators is large. The last alternative is an open case. The estimate uses the Fourier weight of the two sifted endpoint sets as well as the original set. [Raghavan, Proposition 4.2, Lemma 4.10 and the final Fourier calculation](https://arxiv.org/html/2603.27045v3#S4)

## The integer normalization and the exceptional mass

Use Haar probability on the ambient finite cyclic group. Write \(\mu_U=1_U/\mu(U)\) for a uniform probability density, and take normalized Fourier coefficients. In the notation of Proposition 4.2, \(A'\subset B^1\) is a portion of a translate of the original \(A\). Write \(m=\mu(B^1)\), \(\alpha'=|A'|/|B^1|\ge(1-2^{-11})\alpha\), and \(T=\sigma'/m\), where \(\sigma'\ge1+2^{-7}\) is the parameter of the sifted peak. Put

\[
 a_\chi=|\widehat{\mu_{A'}}(\chi)|,\quad
 b_\chi=|\widehat{\mu_{A_1}}(\chi)|,\quad
 c_\chi=|\widehat{\mu_{A_2}}(\chi)|,\quad
 x_\chi=|\widehat{\mu_X}(\chi)|,\qquad w_\chi=x_\chi^k a_\chi^2 b_\chi c_\chi .
\]

The published construction gives a nonnegative convolution with value at zero at least \((1-2^{-9})T\), whose Fourier coefficients have magnitudes \(w_\chi\). It also gives \(\sum a_\chi^2 b_\chi c_\chi\le2^8T\) by the two endpoint energy bounds and Cauchy–Schwarz. Take \(k=24\) in the construction, an absolute constant. For \(S=\{\chi:x_\chi\ge1/2\}\), the weight off \(S\) is at most \(2^{-16}T\).

Here is the precise condition on short expressions. Take the relative spectral representation of \(S\) derived below for \(X\subset B^7\). It uses a dictionary \(\Lambda\) of \(R=O(u^4)\) characters and a set \(H\) of old frequencies controlled on a regular dilate of \(B^7\). Every frequency in \(S\) has the form

\[
 \chi=\zeta+\sum_{j=1}^R n_j\lambda_j,\qquad \zeta\in H ,
\]

with all coefficients in \(\{-1,0,1\}\). Call a frequency **short** if it also admits such an expression using at most \(h\) nonzero coefficients. One may allow integer coefficients with \(\sum|n_j|\le J\) for any prespecified \(J\ge1\) polynomial in \(d+u+1\), where \(d\) is the current Bohr rank. The latter choice only changes the radius estimate; \(J=h\) suffices for signed sums on at most \(h\) generators.

Set \(\delta_0=2^{-14}\), \(\eta=(\delta_0/16)(1+u)^{-2h/(h+1)}\). Call an endpoint product weak when \(b_\chi c_\chi<\eta\). The exceptional alternative is

\[
 \sum_{\substack{\chi\in S,\ b_\chi c_\chi<\eta\\ \chi\ {\rm not\ short}}} w_\chi
 >\delta_0 T. \tag{1}
\]

Only this weighted remainder needs to be small. The rank saving holds whenever there is an eligible dictionary for which (1) fails.

## Preserving the count or gaining density directly

**PROVED ON PAPER.** Suppose first that the entire weak weight in \(S\) is at most \(2\delta_0 T\). Every other frequency in \(S\) lies in the large spectrum at threshold \(\sqrt\eta\) of at least one endpoint set. Each endpoint has relative density at least \(\exp[-O(u^2)]\) in its regular Bohr set or a translate. Those two Bohr sets, \(B^5,B^6\), have the same old defining frequencies. Apply the local lemma below to each endpoint, after recentering the translated set, with accuracy \(\nu=2^{-22}\). Taking the union of the two new frequency sets costs \(O(u^2/\eta)\) in rank and makes \(|1-\chi(y)|\le\nu\) on one regular Bohr set \(V\) for both controlled spectra. The relative radius losses are polynomial in \(d+u+1\).

Translation by any \(y\in V\) changes the smoothed count by at most

\[
 \nu\,2^8T+2(2\delta_0+2^{-16})T < 2^{-9}T .
\]

Thus averaging the translated count over \(V\) retains a value at least \((1-2^{-8})T\). The other convolution factors are probability densities, so \(\|\mu_{A'}*\mu_V\|_\infty\ge(1-2^{-8})T\), just as at the end of Proposition 4.2.

Now suppose the weak weight in \(S\) exceeds \(2\delta_0T\), and (1) fails. The short, weak frequencies have weight at least \(\delta_0T\), hence carry at least \(\delta_0T/\eta\) in **unweighted** \(a_\chi^2\) energy. Choose one short expression per frequency. From the dictionary select a uniform subset of size

\[
 r=\min\!\left(R,\ h+\left\lceil R(4\eta/\delta_0)^{1/h}\right\rceil\right).
\]

Each designated support is contained with probability at least \(4\eta/\delta_0\). This is automatic when \(r=R\). Otherwise sampling without replacement gives at least \(((r-h+1)/R)^h\). Some particular subset therefore retains at least \(4T\) of the raw \(A'\)-energy.

Use a Bohr set \(V\) imposing error at most \(1/(8J)\) on the selected generators and error \(1/8\) on the old frequencies in \(H\), using the small old dilate below. For every retained character, \(|1-\chi(y)|\le1/4\) for \(y\in V\), so \(|\widehat{\mu_V}(\chi)|\ge3/4\). Parseval and the unit mean of the nonnegative convolution give

\[
 \|\mu_{A'}*\mu_V\|_\infty
 \ge\|\mu_{A'}*\mu_V\|_2^2
 \ge(3/4)^2\,4T>T.
\]

This calculation recovers the **local** peak \(T=\sigma'/m\), even when \(\sigma'\) is large. In either branch the physical density of a translate of \(A'\) on \(V\) is at least
\((1-2^{-8})T\mu(A')=(1-2^{-8})\sigma'\alpha'\). It passes to the original set and gives at least the multiplier \((1-2^{-8})(1-2^{-11})\sigma'\) in the published proof.

The first branch adds \(O(u^2/\eta)\) frequencies and the second adds \(O(h+u^4\eta^{1/h})\). Both bounds are \(O_h((1+u)^{4-2/(h+1)})\). If \(R=0\), every short support is empty and selecting the empty dictionary retains its entire energy.

## A local spectral representation with controlled radius

**PROVED ON PAPER.** Let \(B=B(\Gamma,\rho)=\{y:|1-\gamma(y)|\le\rho\ \forall\gamma\in\Gamma\}\) be regular, \(0<\rho\le2\), \(d=\max(1,|\Gamma|)\), and \(Y\subset B\) have relative density \(\beta>0\). For threshold \(0<\tau\le1\), put \(K=\lceil8\tau^{-2}\log(8/\beta)\rceil\). Write \(B_s=B(\Gamma,s\rho)\). Choose a regular \(D=B_s\) with \(1/(4000dK)\le s\le1/(2000dK)\), and set \(H=\Delta_{1/2}(D)=\{\chi:|\widehat{\mu_D}(\chi)|\ge1/2\}\). Then \(\Delta_\tau(Y)\) is contained in \(H\) plus signed sums of fewer than \(K\) generators.

Choose a maximal family \(\Lambda\subseteq\Delta_\tau(Y)\) with no nonempty signed sum in \(H\), using each generator at most once. To bound its length, suppose it contains \(K\) characters. Align phases \(z_j\) so that the mean of \(\Re(z_j\lambda_j)\) on \(Y\) is at least \(\tau\), and form the nonnegative product \(P=\prod_j(1+(\tau/2)\Re(z_j\lambda_j))\). By \(\log(1+x)\ge x-x^2\) for \(|x|\le1/2\) and Jensen, \(\mathbb E_Y P\ge\exp(K\tau^2/4)\).

Let \(\omega=\mu_{B_{1+2Ks}}*\mu_D^{(*2K)}\). On \(B\) this density equals \(1/\mu(B_{1+2Ks})\): subtracting \(2K\) points of \(D\) stays inside the enlarged Bohr set. Regularity gives \(\mu(B_{1+2Ks})\le2\mu(B)\). Thus \(\mathbb E(\omega P)\ge(\beta/2)\exp(K\tau^2/4)>2\). On the other hand \(P\) has constant Fourier coefficient one, and all nonconstant monomials lie outside \(H\); there \(|\widehat\omega|\le2^{-2K}\). Its Fourier coefficient absolute sum is at most \((1+\tau/2)^K\). This gives \(\mathbb E(\omega P)<2\), a contradiction. Maximality now gives the claimed representation, since \(H\) is symmetric and a relation allowing an additional generator must use that generator.

For \(y\in B_{s\ell}\) with \(0<\ell\le1/(100d)\), regularity of \(D\) bounds \(\|\mu_D(\cdot-y)-\mu_D\|_1\le200d\ell\): the intersection contains \(D_{1-\ell}\). Hence \(|1-\zeta(y)|\le400d\ell\) for every \(\zeta\in H\). To make every represented frequency vary by at most \(\nu\in(0,1]\), use \(\ell=\nu/(800d)\) and impose error \(\nu/(2K)\) on \(\Lambda\). A regular Bohr set with old frequencies together with \(\Lambda\) has an admissible radius \(\gg \rho\nu/(d^2K)\), by taking the lesser of the two allowed radii and regularizing within a factor two. For selected words of coefficient sum at most \(J\), the generator accuracy \(\nu/(2J)\) suffices. For a translate of \(Y\), spectral magnitudes are unchanged. This proof spells out a variable-threshold version of the local large-spectrum control needed here. [Bohr regularization, Proposition 4.2 and Lemma 4.10](https://arxiv.org/html/2603.27045v3#S4)

## What the criterion would change

**PROVED ON PAPER, conditional.** In the published setup \(X\subset B^7\) has relative density at least \(\exp[-O(k^2u^4)]\). Taking \(\tau=1/2\) gives the stated dictionary size \(O(u^4)\); the relative endpoint densities give \(K=O(u^2/\eta)\) for \(\tau=\sqrt\eta\). The radii of the relevant old Bohr sets obey the radius bound of Proposition 4.2 up to polynomial factors in \(d+u+1\) and powers already charged to \(\log\sigma'\). The new regularizations only cost further polynomial factors. Since \(\log\sigma'\) is bounded below by an absolute positive constant, the required form of radius control persists.

If (1) could be excluded for fixed \(h\) at every hard step, the existing integer iteration would give
\[
 \log N\ll_h (1+u)^{\,6-2/(h+1)}\log(2+u).
\]
For \(h=1\) this gives power \(1/5\) up to the logarithmic factor; for \(h=2\) it gives \(3/16\). The sparse-word hypothesis allows an entire layer of multi-generator sums and does not require those sums themselves to be dissociated. Ordinary spectral dimension gives no fixed bound on word support: for a subgroup its annihilator can be a full vector space of rank \(R\), containing exponentially many characters, while fixed-support signed words from \(R\) generators number only \(O_h((1+R)^h)\). That example concerns dimension alone. Whether the **weighted** remainder (1) must be small for the good sifted witnesses, or whether a different density increase is available when it is large, remains open. [Rate calculation](Rate-budget-for-the-reflected-hole-route.md) · [Earlier result on dissociated contributions](Direct-density-increment-from-dissociated-cubic-mass.md)
**LEAN-CHECKED.** The exact finite averaging identity and its resulting lower bound for the retained weight hold for arbitrary overlapping generator supports. Lean 4.33.1 checked the six declarations with the three standard axioms. [Lean source](SparseFrequencySelection.lean) · [Axiom report](../work/phase51_sparse_selection_lean.log)
