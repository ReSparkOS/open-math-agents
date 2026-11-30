# The common-bin gain on a balanced quadratic shell

**PROVED ON PAPER.** On a Behrend box in \(D\) dimensions, requiring all three sites of a progression to belong to the same narrow squared-radius bin saves an extra factor of order \(\sqrt w/D^2\) beyond the total-gap test, where \(w\) is the bin width. There is just one additional half-power of \(w\) however many coordinates are used. The result holds for each fixed central bin as well as for a randomized grid of bins. In the usual regime \(D\asymp\sqrt{\log N}\), this affects the admissible width by a constant factor; it preserves the leading square-root-of-log coefficient. [Total-gap transfer](Height-window-transfer-from-the-small-gap-distribution.md) · [Progression-mass variational comparison](Progression-mass-and-random-deletion.md)

## An exact step-volume formula

Let \(H(x)=|x|^2\), fix a middle \(x\in\mathbb R^D\) with \(r=|x|>0\), and give the grid of width-\(w\) bins an independent uniform phase. Write \(J_D(r,w)\) for the Lebesgue volume of steps \(s\) for which \(H(x),H(x-s),H(x+s)\) use the same bin, averaged over that phase. Let \(V_j\) denote the Euclidean unit ball volume in dimension \(j\), with \(V_0=1\). Put \(n=(D-1)/2\) and \(\alpha=w/(4r^2)\). For \(0<\alpha<2\),
\[
 J_D(r,w)=\frac{V_{D-1}w^{(D+1)/2}}{r}
 \int_0^1\int_0^{t/2}(t-v-\alpha v^2)^n\,dv\,dt.
\]
The last integral lies between \((1-\alpha/2)^n I_D\) and \(I_D\), where
\[
 I_D=\frac{1-2^{-(D+1)/2}}{((D+1)/2)((D+3)/2)}.
\]

Indeed the height offsets from the middle are \(|s|^2\pm2x\cdot s\). Their range together with zero is the larger of \(4|x\cdot s|\) and \(|s|^2+2|x\cdot s|\). The probability over bin phase is one minus that range divided by \(w\), clipped at zero. Write the longitudinal step as \(wv/(2r)\) with either sign, and the transverse step as \(\sqrt w\,z\). Integrating the clipped probability by its level sets gives \(0<v<t/2\) and \(|z|^2<t-v-\alpha v^2\). The transverse ball and the two signs give the formula. On this triangle \(v^2/(t-v)\le1/2\); integrating at \(\alpha=0\) proves the bounds.

The total-gap condition \(H(x-s)+H(x+s)-2H(x)\le2w\) is simply \(|s|^2\le w\), of volume \(V_Dw^{D/2}\). If \(D\to\infty,\ r^2/D\to\kappa>0\), and \(w\to0\), the sharper common-bin to total-gap ratio is
\[
 \left(\frac4{\sqrt{2\pi\kappa}}+o(1)\right)\frac{\sqrt w}{D^2}.
\]
Here \(V_{D-1}/V_D\sim\sqrt{D/(2\pi)}\) by the ball-volume formula and Stirling's formula. The additional half-power is the single longitudinal coordinate. Every transverse coordinate retains its \(\sqrt w\) scale.

## Fixed shells and a physical product box

First let \(D\ge3\). For \(0\le u\le1\) let \(J_u(r)\) denote the unrestricted step volume when the middle sits a fraction \(u\) above the lower bin endpoint. Then \(rJ_u(r)\) is nondecreasing in \(r\). To see this use \(v=2x\cdot s/w\) and \(z=|s|^2/w\). The fixed-bin inequalities are \(0\le u+z\pm v\le1\). After multiplying by \(r\), the other radial density factor is proportional to \((z-\alpha v^2)^{(D-3)/2}\) on \(z>\alpha v^2\). Both the region and this nonnegative weight increase with \(r\). In particular, for the genuine fixed Euclidean annulus \(R^2\le |x|^2\le R^2+w\), conditioning on its middle and integrating over \(u\) produces the preceding asymptotic too when \(R^2/D\to\kappa\). Indeed the middle density in \(u\) is proportional to \((R^2+wu)^{(D-2)/2}\), uniformly constant up to relative \(1+O(w)\) in this regime. The monotonicity sandwiches the conditional step integral between those at \(R\) and \(\sqrt{R^2+w}\), up to their radius ratio.

More concretely, fix \(0<a<b<1,\ b-a<1/2\) and a constant \(K\). Draw the middle uniformly in the torus box \((a,b)^D\) and condition on
\[
       H(x)\in[E,E+w],\qquad |E-D\mu|\le K\sqrt D,\qquad
       \mu=(a^2+ab+b^2)/3.
\]
For a Haar-random torus step, count rows whose endpoints stay in the box. As \(D\to\infty\) and \(D\sqrt w\to0\), **uniformly for every such deterministic bin**, the ratio of common-bin probability to total-gap probability is
\[
 \left(\frac4{\sqrt{2\pi\mu}}+o(1)\right)\frac{\sqrt w}{D^2}.
\]
Every occupied torus row here is an ordinary row: \(2(b-a)<1\) forces the possible integer carry in each midpoint equation to be zero.

For details, let \(f_D\) be the density of the sum of \(D\) independent copies of the square of a uniform \((a,b)\) variable. On the central band \(f_D\asymp_K D^{-1/2}\); globally \(f_{D-1}\le C/\sqrt D\) and \(|f_D'|\le C/D\). These estimates follow directly by Fourier inversion. The one-site density on \((a^2,b^2)\) is a bounded-variation multiple of \(z^{-1/2}\), so its characteristic function is \(O(1/|t|)\) at infinity, has modulus strictly below one on every compact set away from zero, and after centering equals \(1-\sigma^2t^2/2+O(|t|^3)\) near zero with \(\sigma>0\). Under \(t=v/\sqrt D\) the inversion integrand converges in \(L^1\) to the Gaussian, by a Gaussian majorant near zero and the exponential bound on the remainder. This yields the central Gaussian lower bound and global upper bound. Multiplication by \(|t|\) in the same majorization gives the derivative estimate.

Condition on any energy in the bin. Integrating out one coordinate using \(f_{D-1}/f_D\) bounds the chance that it lies within \(\sqrt w\) of a wall by \(C_K\sqrt w\). A union bound shows that the fraction of middles near any wall is \(O_K(D\sqrt w)\) at each energy. For all other middles, every step with \(|s|\le\sqrt w\) stays in the box. The full-space step volume depends only on the energy, so deleting the wall-near centers costs at most this relative fraction in each conditional integral. Finally \(f_D(E+wu)/f_D(E)=1+O_K(w/\sqrt D)\) on \(0\le u\le1\). Integrate using the preceding monotonicity sandwich; the gap mask itself has the unreduced ball volume up to the same relative wall error.

**Consequence for the deletion comparison.** Let \(\log N/D^2\to\gamma\in(0,\infty)\). The total-gap balance \(N V_D w_0^{D/2}=1\) and the true common-bin conditional balance have widths with \(w_{\rm bin}/w_0\to e^{2\gamma}\). In fact \(\log V_D=O(D\log D)\), and the extra term is precisely one half-power of the width times a factor polynomial in \(D\). Both widths are exponentially small in \(D\) and satisfy the wall condition. Replacing the balance constant by any fixed positive number leaves this limit unchanged. This is an obstruction to a change of leading coefficient by common-bin counting alone on the fixed smooth product-box model. It supplies no unrestricted upper bound on the integer Roth number. Cross-chart rows, singular height profiles and additional independently selected constraints require their own analysis.

**COMPUTED.** Two rational polynomial expansions of the double integral agree for 33 positive parameter pairs in dimensions \(1,3,\ldots,21\), and both obey the displayed two-sided bounds. In dimension three its exact value is \(1/8-\alpha/96\). [Rational replay](../work/phase37_joint_bin.py) · [Transcript](../work/phase37_joint_bin.log)

