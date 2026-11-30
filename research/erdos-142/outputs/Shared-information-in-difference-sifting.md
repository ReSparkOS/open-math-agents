# The cost of a common witness for popular differences

**PROVED ON PAPER.** On the prime cyclic progression-deficit example, a pair of uniform marginals can land in the required high-correlation level with probability tending to one at mutual information \(\Theta(L)\). Generating such a pair independently given a shared witness requires \(\Omega(L^2)\) information about the pair. A single coupling attains both orders and meets the endpoint energy budget. More generally, every transcript \(Z\), including a sequence of adaptive observations, obeys
\[
 \frac{I((X,Y);Z)}{L^2}+\frac{I(X;Y\mid Z)}{L}\ \ge c>0.
\]
The statement applies to arbitrary couplings with Haar marginals and success probability at least \(9/10\). All information uses natural logarithms. Conditional independence makes the second term zero. The infimum of the first numerator under conditional independence is Wyner's common information. The result prices a global sifting step. A cheap direct density increment already exists on this example, which has a progression deficit and can contain proper progressions. [Prime cyclic input and direct increment](Prime-cyclic-restricted-support-on-an-interval.md) · [Wyner's definition](https://doi.org/10.1109/TIT.1975.1055346)

## A general shell estimate

**PROVED ON PAPER.** Let \(d\to\infty\), \(\sqrt d=o(t)\), \(t=o(d)\), and fix \(0<a<b\). On \(\mathbb Z/P\), take \(P>128^{3d}\) prime, \(a_i=128^i\), \(0\le i<d\), and put
\[
 \phi(x)=2\cos(2\pi x)+2\cos(4\pi x),\qquad T(z)=\sum_{i<d}\phi(a_i z/P).
\]
Write \(H_v=\{z:T(z)\ge v\}\). For any \(H_{bt}\subseteq S\subseteq H_{at}\), if \(X,Y\) are marginally uniform and \(\Pr[X-Y\in S]\ge9/10\), then for any auxiliary \(Z\)
\[
 \frac{I((X,Y);Z)}{t}+\frac{d\,I(X;Y\mid Z)}{t^2}\ge c_a. \tag{1}
\]
All sufficiently large \(d\) are covered. Only the lower threshold is needed for this bound.

For independent marginals with densities bounded by \(e^k,e^\ell\) relative to Haar, the prime-cycle product-kernel estimate gives
\[
 \Pr[T(X-Y)\ge at]\le\exp[-a\lambda t+16d\lambda^2+512\lambda(k+\ell)].
\]
Indeed, take equal noise parameters \(u^2=v^2=64\lambda\) in the fixed-radix kernel factorization. The proof works for all nonnegative densities by \(L^p\) contraction and \(\|f\|_p\le\|f\|_\infty^{1-1/p}\) for mean-one \(f\). Choose \(\lambda=at/(64d)\), so the parameters are permitted eventually. Whenever \(k+\ell\le at/2048\), the probability is at most \(e^{-c_1t^2/d}\) with \(c_1=a^2/128\). [Four-multiplier identity and hypercontractivity](Prime-cyclic-restricted-support-on-an-interval.md)

Condition on \(Z=z\). Let \(P_z\) be the conditional joint law, \(Q_z\) the product of its marginals, and \(K_z,E_z\) their relative entropies from Haar. For a marginal density \(f\) with relative entropy \(K\), the event \(\log f>40(K+1)\) has marginal probability below \(1/40\), since \(\mathbb E_f(\log f)_+\le K+1/e\). Remove both such marginal tails and denote by \(G_z\) the event that the endpoints survive and their difference belongs to \(S\). The two normalized truncated densities have total log supremum at most \(40(K_z+E_z+2)+2\). Thus, for \(K_z+E_z\le\eta t\) with \(\eta=a/327680\), the product estimate gives \(Q_z(G_z)\le e^{-c_1t^2/d}\) eventually. The discarded tails have probability at most \(1/20\) under the original joint law as well.

Binary data processing gives \(D(P_z\|Q_z)\ge P_z(G_z)\log(1/Q_z(G_z))-\log 2\). Markov's inequality bounds the probability of the remaining components by \(\mathbb E(K_z+E_z)/(\eta t)\). Consequently
\[
 9/10\le 1/20+
 \frac{I(X;Z)+I(Y;Z)}{\eta t}+
 \frac{I(X;Y\mid Z)+\log 2}{c_1t^2/d}.
\]
Here the equality of expected marginal deficits and mutual informations uses the two Haar marginals. Since each marginal information is at most \(I((X,Y);Z)\), this proves (1). With nonuniform marginals one can add their two relative entropies from Haar to the numerator of the middle term.

**LEAN-CHECKED.** For finite probability spaces, Lean proves the rare-event relative-entropy inequality and the full weighted summation over good and bad transcript components, allowing zero probability atoms. The latter theorem takes the survival and product-rarity bounds as hypotheses. The prime-cycle hypercontractivity, construction and asymptotic estimates are proved on paper. [Finite information proof](SiftedSharedInformation.lean) · [Lean transcript](../work/phase24_shared_information_lean.log)

## One coupling attaining both orders

**PROVED ON PAPER.** Put \(\kappa=1/8\), \(v=\kappa^2\). Choose \(r=\lceil (b+1)t/(4v)\rceil\) coordinates. Below, \(r\) may be any integer with \(4vr\ge (b+\delta)t\), where \(\delta>0\) is fixed and \(r=O(t)\). Take a fixed list of \(2^r\) coordinate subsets of size \(r\), with repetitions permitted. A witness chooses a list position uniformly, giving a set \(J\), and independent uniform residues \(w_i\in\mathbb Z/5\) for its coordinates. Given the witness, independently draw both physical endpoints from the probability density
\[
 f_{J,w}(x)=\prod_{i\in J}\bigl(1+\kappa\phi(a_i x/P-w_i/5)\bigr).
\]
It is positive and integrates to one for every witness. Bounded-digit orthogonality holds because a sum \(\sum k_i128^i\) with \(|k_i|\le12\) has magnitude less than \(P\); if it vanishes, successive reduction modulo 128 shows all digits zero. Averaging over \(w\) gives exactly Haar marginals. On averaging the joint density over \(w\) at fixed \(J\), it is \(q_J(x-y)\), where \(q_J(z)=\prod_{i\in J}(1+v\phi(a_i z/P))\). Five residues suffice since the total degree in each phase is at most four. Even at a fixed phase vector the difference density is \(q_J\), by averaging over the physical starting point.

Under \(q_J\), the mean of \(T\) is \(4vr\), and the variance is at most \(16d\), by digit orthogonality and \(|\phi|\le4\). Thus the success probability tends to one for every component. The witness entropy is at most \(r\log10\).

To control ordinary mutual information for the *same* pair, write \(q\) for the list average of \(q_J\). The joint law has density \(q(x-y)\), so \(I(X;Y)\le\log\mathbb E q^2\) by Jensen. For two list entries \(J,K\),
\[
 \mathbb E q_Jq_K=(1+4v^2)^{|J\cap K|}.
\]
Choose the list entries independently and uniformly among all \(r\)-subsets, then fix a realization no worse than the expectation. Writing \(b_0=1+4v^2<2\), its average diagonal contribution is at most \(b_0^r/2^r\le1\). For independent entries, expand \(b_0^{|J\cap K|}\) in binomial coefficients. The expectation of the order-\(j\) coefficient is \({r\choose j}(r)_j/(d)_j\le {r\choose j}(r/d)^j\). Hence
\[
 \mathbb E q^2\le 1+(1+(b_0-1)r/d)^r\le 1+e^{(b_0-1)r^2/d}.
\]
This yields \(I(X;Y)=O(t^2/d)\), while \(I((X,Y);Z)\le H(Z)=O(t)\). The opposite inequalities follow from (1), first with a constant transcript and then with the full witness. Independently revealing the full witness with probability \(s\), and otherwise reporting a fixed symbol, gives shared information \(sI((X,Y);Z)\) and residual dependence \((1-s)I(X;Y)\). Thus the orders in (1) are simultaneously sharp along the tradeoff.

For a multiscale intersection procedure that leaves independent draws after its transcript, a transcript with at most \(q^k\) possible values must satisfy \(k\log q=\Omega(t)\). This follows from \(I((X,Y);Z)\le H(Z)\le k\log q\), regardless of the order of its queries. On the example below this excludes \(O(L)\) bounded-alphabet shared decisions. The conjectural \(O(L^3)\) per-increment frequency budget remains possible. A rank bound on prime-cycle characters requires specifying how many distinguishable values the procedure uses for each character.

## Actual endpoint sets and the sifting energy

**PROVED ON PAPER.** For the earlier actual set \(A\subseteq\mathbb Z/P\), let \(d=m^3,t=m^2\), so \(L=\log(2/\alpha)=\Theta(m)\). Uniformly off zero, \(\log R_A=T/m^2+o(1)\), and \(R_A(0)=1/\alpha\). The full level \(S=\{R_A\ge381/256\}\) satisfies the shell hypotheses with \(a=1/4,b=1/2\) eventually. At \(r=9m^2\) the mean score is \((9/16)m^2\), so component success tends to one. Each endpoint's difference energy against \(A\) tends to \(e^{9/16}<3\). Indeed the model autocorrelation is \(R_F=\prod_i(1+m^{-2}\phi_i)\); hence \(\langle q_J,R_F\rangle=(1+4v/m^2)^r\), uniformly in \(J,w\). The true autocorrelation is multiplicatively \(1+o(1)\) times the model off zero, and the diagonal contribution is at most \((1+4v)^r/(P\alpha)=o(1)\). [Indicator construction and uniform estimates](Prime-cyclic-restricted-support-on-an-interval.md)

There is also a conditional representation by independent *uniforms on actual endpoint sets*, preserving exactly this same joint law. Write \(f=f_{J,w}\), \(M=(1+4\kappa)^r\). Include sites in \(B\) independently with probabilities \(f(x)/M\), then size-bias the law of \(B\) by \(|B|/\mathbb E|B|\). Sampling uniformly from this size-biased set gives marginal density exactly \(f\), by cancellation of \(|B|\). Draw two sets this way independently given the original witness. The resulting transcript \(Z'\) includes both sets. Its information about the pair is at most the expected sum of their log inverse densities, which is \(O(r)\).

For details, before size bias the density of \(B\) has mean \(1/M\). Its raw energy is \(P^{-2}\sum_{x,y\in B}R_A(x-y)\); its expectation differs from \(M^{-2}\langle q_J,R_A\rangle\) by at most \(R_A(0)/(PM)\). Changing one site affects the two observables by at most \(1/P\) and \(2/P\), since \(R_A\) is nonnegative and has mean one. At absolute tolerance \(P^{-1/4}\), bounded differences gives failure probability \(O(e^{-c\sqrt P})\), uniformly in the witness. Size bias increases this by at most \(M\). Because \(r=O(m^2)\) and \(P>128^{3m^3}\), the errors are \(o(M^{-2})\), and even the bad-event contribution to the expected log inverse density is \(o(1)\). Thus with probability tending to one, both actual endpoint energies are below three and both sizes are \((1+o(1))P/M\). Averaging conditional failures gives success tending to one in probability over those rectangles. This representation controls the transcript's information about the endpoints; the finite \(10^r\) label bound above applies to the original weighted construction.

**COMPUTED.** The exact verifier checks the phase-averaged joint law on a prime cycle, the score mean and variance, the codebook overlap formula, and size-biased endpoint recovery. [Standalone finite verifier](../work/phase24_sifting_common_information.py)
