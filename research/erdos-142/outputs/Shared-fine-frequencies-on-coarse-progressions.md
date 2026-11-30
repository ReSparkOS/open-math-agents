# A shared fine frequency on many coarse progressions

**PROVED ON PAPER.** Let \(p\ge 73\) be prime and let \(A\subset\mathbb Z/p^2\mathbb Z\) contain no nonconstant three-term progression. Represent each point uniquely as \(r+pu\), where \(0\le r<p\) and \(u\in\mathbb F_p\). Let \(F_r\) be its fiber of high digits and \(\alpha_r=|F_r|/p\). Fix \(0<\beta\le1\), let \(D=\{r:\alpha_r\ge\beta\}\), and suppose \(D\) contains \(M>0\) **ordered** nonconstant progressions \((a,b,c)\), with \(a+c=2b\) modulo \(p\). Each has an integer carry \(k=(a+c-2b)/p\in\{-1,0,1\}\).

There is a nonzero frequency \(t\) witnessing a negative Fourier contribution on at least

\[
 W_*=\left(\frac{19\beta M}{360|D|}\right)^2
\]

of these progressions. On at least

\[
 \frac{W_*}{3\cdot72^2}\left(\frac{\beta}{192}\right)^3
\]

of them, a **single carry** \(k\) and **three fixed high-digit sets** \(B_-,B_0,B_+\subset\mathbb F_p\) work simultaneously. The sets are centered arcs in the frequency coordinates \(t,2t,t\), respectively. Their centers \(s_-,s_0,s_+\) in the high-digit group satisfy \(s_-+s_++k=2s_0\). For each surviving \((a,b,c)\), each of the three role densities in its designated set is at least \(1+\beta/96\) times that fiber's original density. The sets themselves contain at least \(\beta p^2/(1536\pi^2)\) solutions of \(u+w+k=2v\). The actual fibers still have zero solutions of this equation.

## Extracting one signed frequency

**PROVED ON PAPER.** Write \(e_p(u)=\exp(2\pi i u/p)\), and for \(r\in D\) set \(z_r(t)=|F_r|^{-1}\sum_{u\in F_r}e_p(tu)\). Orthogonality gives \(\sum_t|z_r(t)|^2=1/\alpha_r\). On any of the \(M\) low progressions a fine solution would be a nonconstant progression in \(A\). Character orthogonality applied to three independent uniform points of the fibers therefore gives

\[
 0=1+\sum_{t\ne0} e_p(kt)z_a(t)z_c(t)\overline{z_b(2t)} .
\]

Remove frequencies at which any one of the three magnitudes is below \(\beta/5\). Each of the three exclusions costs at most \(1/5\) in total absolute value, by Cauchy–Schwarz and Parseval on the other two factors. Doubling permutes the frequencies. At most \(25/\beta^3\) frequencies remain, by Parseval on \(a\). The remaining terms with negative real part of magnitude less than \(\beta^3/72\) cost at most \(25/72\). Consequently the terms witnessing

\[
  |z_a(t)|,|z_c(t)|,|z_b(2t)|\ge\beta/5,\qquad
  \Re\!\left(e_p(kt)z_a(t)z_c(t)\overline{z_b(2t)}\right)\le-\beta^3/72
\]

have total negative real mass at least \(1-3/5-25/72=19/360\) per progression.

Let \(W_t\) count the progressions witnessed by \(t\). Since the endpoints uniquely determine the middle, Cauchy–Schwarz bounds the total absolute contribution at \(t\) by

\[
 \sum_{\text{witnesses at }t}|z_a(t)z_c(t)|
 \le\sqrt{W_t}\left(\sum_{a,c\in D}|z_a(t)|^2|z_c(t)|^2\right)^{1/2}
 =\sqrt{W_t}\sum_{a\in D}|z_a(t)|^2.
\]

Summing over frequencies and using Parseval once more gives \(19M/360\le\sqrt{\max_t W_t}\,|D|/\beta\). This proves the first bound. Fix a maximizing nonzero \(t\), then retain the most frequent carry among its witnesses, losing at most a factor three.

## Choosing compatible centers

**PROVED ON PAPER.** The normalized mean of \(1+\cos(2\pi j(u-s)/p)\) on a fiber, at frequency \(j\), is \(1+\Re(e_p(-js)z_r(j))\). For any fixed witnessed triple, the three optimal center angles are the arguments of \(z_a(t),z_b(2t),z_c(t)\). The desired center constraint in angle coordinates is

\[
 \phi_-+\phi_++2\pi tk/p=\phi_0\pmod{2\pi}.
\]

The mismatch of the optimal angles has a representative in \([-\pi,\pi]\). Adjust the two endpoint angles by minus one third of this mismatch and the middle angle by plus one third. This gives exactly compatible targets on the real circle, each within \(\pi/3\) of its optimum.

Choose \(s_-,s_+\) independently uniformly in \(\mathbb F_p\), then set \(s_0=(s_-+s_++k)/2\). Each endpoint angle has probability at least \(1/72\) of lying within \(\pi/36\) of its adjusted target, since this arc has normalized length \(1/36\). When both events hold the middle angle lies within \(\pi/18\) of its adjusted target. All three angles are within \(7\pi/18\) of their optima, where the cosine exceeds \(1/4\). Each smooth mean is therefore at least \(1+\beta/24\). Averaging yields one fixed choice of the three compatible centers with this property for at least \(W_* /(3\cdot72^2)\) low progressions.

## Turning the cosine weights into arcs

**PROVED ON PAPER.** At one of these centers write \(K(u)=1+\cos(2\pi j(u-s)/p)\) and \(\mu\) for uniform measure on \(\mathbb F_p\). For \(T\) uniform in \([0,2]\) let \(B(T)=\{u:K(u)\ge T\}\). The surplus

\[
 X(T)=\frac{|F_r\cap B(T)|}{|F_r|}-\mu(B(T))
\]

lies in \([-1,1]\) and has mean at least \(\beta/48\), by integrating the level sets of \(K\). The thresholds outside \([\beta/192,\,2-\beta/192]\) have total probability \(\beta/192\). It follows that with probability at least \(\beta/192\) the threshold is inside this interval and \(X(T)\ge\beta/96\). Indeed the complementary upper bound for the expectation is \(\beta/192+\beta/96\) plus the probability of this good event. A successful arc has relative density \(|F_r\cap B(T)|/|B(T)|\ge\alpha_r(1+\beta/96)\).

Choose independent thresholds in the three roles. Averaging fixes their values simultaneously for the claimed number of low progressions. Centers and carry retain their previous exact compatibility. All three arcs have angular half-width at least \(\rho=\sqrt{\beta/96}\), since \(1-\cos u\le u^2/2\). For each endpoint choose a fine site within angular distance \(\rho/2\) of its center. Each has \(2\lfloor p\rho/(4\pi)\rfloor+1\ge p\rho/(4\pi)\) possibilities. Its partner endpoint determines a unique fine middle in the middle arc, because the middle's \(2t\)-angle deviates from its center by the sum of the endpoint deviations. This proves the claimed lower bound on ambient candidate rows. The arcs can have different widths, and the middle uses the doubled frequency.

## When the coarse fibers are nearly uniform

**PROVED ON PAPER.** Let \(\alpha=|A|/p^2>0\). If every \(\alpha_r\le(1+\eta)\alpha\) with \(\eta=\alpha/1000\), set \(\beta=(1-4\eta)\alpha\). Comparing total fiber mass with the assumed ceiling shows \(|D|\ge4p/5\). For uniform ordered low endpoints, the endpoints and their middle are each uniform, so at least \(2p^2/5-p\) ordered nonconstant low progressions lie entirely in \(D\). The theorem gives common compatible arcs with increased density on \(\Omega(\alpha^5p^2)\) such progressions. On all three fibers the new density is at least \((1+\alpha/200)\alpha\), since \(\beta(1+\beta/96)\ge(1+\alpha/200)\alpha\). Thus either one complete low fiber already has density greater than \((1+\alpha/1000)\alpha\), or the stated many-progression conclusion holds.

Earlier work obtained a single step improving many ordinary integer fibers and an interval-balanced Fourier estimate. Here the witnesses retain the three roles of actual ordered low progressions, the sign of their Fourier contribution, and one common carry under which the high arcs have compatible centers. The argument uses Fourier analysis. The coarse progressions carrying the gain can be sparse and the theorem supplies no further iteration or improved bound for \(r_3(N)\). Its hypotheses are cyclic: a cap in \([0,p^2)\) can acquire progressions after reducing modulo \(p^2\). An integer cap supported in an interval of diameter less than \(p^2/2\) embeds faithfully, with densities computed in that larger ambient group. [Earlier integer-fiber result](Simultaneous-increments-in-integer-fibres.md)

**PROVED ON PAPER.** The size of the region carrying the gain can be measured separately from its shape. In the nearly uniform case write \(J\gg\alpha^5p^2\) for the number of surviving coarse progressions. Their left and right endpoint projections have size product at least \(J\), since the endpoints determine the middle. Choose the larger projection \(R\), of size at least \(\sqrt J\). Use its fixed role arc \(B\), which has at least \(c\sqrt\alpha\,p\) sites by the width bound. The region \(\{r+pu:r\in R,\ u\in B\}\) therefore contains at least \(c'\alpha^3p^2\) ambient sites, and \(A\) has density at least \((1+\alpha/200)\alpha\) throughout it on average. Summed over the surviving coarse progressions, the three role regions admit at least \(c''\alpha^6p^4\) distinct ordered *ambient* fine completions. These statements count genuine available locations and distinct candidate triples. The low projection \(R\) may be irregular. Its cardinality alone does not permit another application of the theorem inside the region.

**COMPUTED.** Exact rational bounds for the character tests and an integer check of compatible arcs give a concrete example in a cap of size 32 modulo 289, with low fibers of size at least two retained. Frequency 6 witnesses 54 of 70 proper ordered low progressions. A single compatible triple of width-7 arcs works on eight of them, each with 37 potential completions and none occupied. Wider arcs work on all 22 witnesses of carry \(-1\). The examples are below the theorem's conservative prime cutoff and are verified directly. [Frequency checker](../work/phase50_shared_frequency.py) · [Transcript](../work/phase50_shared_frequency.log) · [Compatible-arc certificate](../work/phase50_compatible_arcs.py) · [Exact output](../work/phase50_compatible_arcs.log)
