# Tagged cyclic rotations of an ordinary progression-free set

**PROVED ON PAPER.** Fix an integer \(k\ge16\) and any nonempty ordinary progression-free set \(A\subseteq[0,3^k)\) of density \(\alpha\). Put \(s=\lceil4\log_2 k\rceil\) and \(n=k+s+2\). There is an ordinary progression-free set \(S\subseteq[0,3^n)\) with density exactly

$$\alpha'=\frac{\alpha}{9}\left(\frac23\right)^s.$$

For every ternary linear form \(v\cdot x\) on the \(n\) digit positions having a nonzero coefficient among the lowest \(k+1\) digits, and every \(c\in\mathbb F_3\), one has

$$\left|\Pr_{x\in S}[v\cdot x=c]-\tfrac13\right|<1/k.$$

The length increase in digit positions and the loss in log density are both \(O(\log k)\). In particular this transformation preserves a lower-bound coefficient measured on the \(\sqrt{\log N}\) scale along any sequence of inputs with finite such coefficient.

## Construction and proof

**PROVED ON PAPER.** Set \(Q=3^{k+1}\) and let \(T\subseteq[0,3^s)\) consist of the integers having only digits 0 and 1. This is an ordinary cap. Indeed the residual of three digits lies in \([-2,2]\), so a zero integer midpoint residual forces the lowest digit residual to vanish modulo three and hence exactly. Induction works for the remaining digits, and a zero residual for binary digits requires all three equal.

For each \(b\in T\) choose a translation \(t_b\) independently and uniformly in \(\mathbb Z/Q\). Using the least nonnegative residue, put

$$S=\{3Qb+[(a+t_b)\bmod Q]:b\in T,\ a\in A\}.$$

The tags occupy disjoint intervals, giving \(2^s|A|\) sites and the asserted density. For any ordinary progression in \(S\), the residual of the three low parts has absolute value at most \(2(Q-1)<3Q\). Its high contribution is a multiple of \(3Q\), so both contributions vanish separately. The cap property of \(T\) forces the three tags to agree. Within one tag the three restored original values of \(A\) satisfy the midpoint equation modulo \(Q\). Their residual has absolute value at most \(2(3^k-1)<Q\), so it is an ordinary midpoint equation. Its only solutions on \(A\) are constant.

For fixed \(v,c\) and a single tag \(b\), consider the fraction of its sites with \(v\cdot x=c\). This random variable is in \([0,1]\). For each fixed \(a\), \([(a+t_b)\bmod Q]\) is uniform on all \(k+1\) inner ternary digits. The fixed higher digits add one constant to the form, so the expected fraction equals \(1/3\). Each tag contributes equal weight, and different tags use independent translations. Hoeffding's inequality bounds the probability of a deviation at least \(1/k\) by \(2\exp(-2\cdot2^s/k^2)\le2\exp(-2k^2)\). There are at most \(3^{n+1}\) choices of form and phase. For \(k\ge16\) one has \(4\log_2 k\le k\), hence \(n\le2k+2\) and \(2\cdot3^{n+1}\exp(-2k^2)<1\). A single choice of translations works for every form.

## Consequence for marginal density increments

**PROVED ON PAPER.** For any linearly independent forms \(v_1,\ldots,v_r\) and any chosen phases \(c_i\), put \(p_i=\Pr_S[v_i\cdot x=c_i]\). Then

$$\sum_{i=1}^r D_{\rm Ber}(p_i\Vert 1/3)
\ \le\ (s+1)\log 3+\frac{9n}{2k^2}.$$

At most \(s+1\) of the independent forms can use only higher digits. For these the divergence is at most \(\log3\). For every other form use \(D_{\rm Ber}(p\Vert q)\le(p-q)^2/[q(1-q)]\), obtained from \(\log u\le u-1\). The same argument gives \((s+1)\log3+9n/k^2\) for the sum of the divergences of the *full three-phase distributions* from uniform, since \(D(P\Vert U)\le3\sum_c(P(c)-1/3)^2\). Thus either sum of individual marginal divergences can contribute at most \(O(\log k)\) on these caps, for *any* independent directions. Joint distributions can still carry information. In particular, conditioning on a single complete outer tag recovers a rotated copy of the input.

**COMPUTED.** A small instance checks every ordinary triple and every linear form touching an inner digit using exact integer counts. It illustrates the construction with fewer tags than the uniform asymptotic theorem requires. [Exact checker](../work/phase39_dual_rotations.py) · [Transcript](../work/phase39_dual_rotations.log)
