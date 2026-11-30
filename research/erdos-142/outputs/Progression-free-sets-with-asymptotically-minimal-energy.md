# Progression-free sets with asymptotically minimal additive energy

**PROVED ON PAPER.** Let \(P\) tend to infinity through primes. Suppose \(T\subset\mathbb F_P\) contains no nonconstant three-term progression, has density \(\sigma=e^{-t}\), and \(t\to\infty\) with \(t=O(\sqrt{\log P})\). There is a progression-free \(C\subset\mathbb F_P\) of density \(\alpha\) such that
\[
 \log(1/\alpha)\le t+O(\sqrt t),\qquad
 E(C)=(1+o(1))\,|C|^4/P.                                      \tag{1}
\]
Here \(E(C)\) counts ordered solutions to \(x+y=z+w\) in \(C^4\). The input energy may be arbitrary. For each fixed integer \(B\ge1\) we can also require that \(x+z-2y\in[-B,B]\pmod P\) for \(x,y,z\in C\) forces \(x=y=z\). Constants in this strengthened conclusion may depend on \(B\).

For integer extremizers this reduces the leading logarithmic density deficit to the class with asymptotically minimal cyclic energy. The reduction and its quantifiers are given below. All logarithms are natural.

## The input on a smaller prime cycle

Call \(U\subset\mathbb F_M\) *robust* if \(i+k-2j\in\{-1,0,1\}\) forces \(i=j=k\), including rows with repeated sites. For every sufficiently large prime \(M\) there are robust tags with
\[
 h=|U|\asymp\sqrt{M\log M},\qquad M E(U)/h^4=1+o(1).
 \tag{2}
\]
We use the proof for the three defects given in the companion note. It applies Theorems 1.1 and 1.2 of Bennett and Bohman after removing vertices with shared links and completing the hypergraph to a regular one. Their Corollary 2.1 already gives ordinary progression-free sets with normalized \(U^2\) error \(o(1)\) at the random-greedy size. Shao's Theorem 1.1 gives small normalized progression counts with \(U^s\) uniformity for every fixed \(s\ge2\). The argument here concerns absence of progressions and transfer of the density of a prescribed input at \(s=2\). [Three-defect tag lemma](Filling-whole-tag-cells-in-a-prime-cap.md) · [Bennett and Bohman](https://arxiv.org/html/1308.3732) · [Shao](https://arxiv.org/html/2611.29676v1)

## From tags to a mask on the ambient cycle

Use \(\widehat f(k)=P^{-1}\sum_x f(x)e^{-2\pi ikx/P}\). For any finite nonempty \(C\), with \(\nu_C=P1_C/|C|\), Fourier orthogonality gives
\[
  \|\nu_C-1\|_{U^2}^4
    =\sum_{k\ne0}|\widehat{\nu_C}(k)|^4=PE(C)/|C|^4-1.
\]
In particular the lower bound \(E(C)\ge|C|^4/P\) is exact as an inequality.

The following argument accepts robust tags \(U\) of **any** size \(h\) satisfying \(ME(U)/h^4=1+o(1)\). Take \(M=P^{o(1)}\) with \(M\to\infty\). In the unit circle, give each full cell \([j/M,(j+1)/M)\), \(j\in U\), weight \(M/h\), and all other cells weight zero. The circle mask has mean one. At a lag \((a+s)/M\), \(0\le s\le1\), its autocorrelation is the linear interpolation between \(M|U\cap(U-a)|/h^2\) and \(M|U\cap(U-a-1)|/h^2\). Jensen's inequality bounds its integrated squared autocorrelation by \(ME(U)/h^4\). The constant coefficient gives the reverse lower bound one.

On the \(P\)-point grid let \(I_j\) be the corresponding cell in integer representatives. For output robustness one may trim distance \((B+1)/P\) from both ends of each circle cell before sampling. Write \(W=(M/h)\sum_{j\in U}1_{I_j}\) on the grid, with the trim understood. Then
\[
 \widehat W(0)=1+o(1),\qquad \sum_{k\ne0}|\widehat W(k)|^4=o(1).
 \tag{3}
\]
Indeed couple three independent uniform circle points to their lower grid points by rounding down. The fourth additive site is their signed sum modulo one, differing from its grid version by at most \(3/P\) in circle distance. Each of the four sites is uniform on the circle. A membership difference, including trimming, requires one of them to lie within \((B+4)/P\) of a tag-cell boundary. Thus the error in the normalized fourth energy is \(O_B((M/h)^4 h/P)=o(1)\), and the same single-site coupling handles the mean. This includes wraparound.

## Independent copies inside the cells

Let the cap put into the cells have density \(s\), with \(1/s=P^{o(1)}\). For ordinary progression avoidance take the original \(T\), \(s=\sigma\). Choose independent uniform invertible affine maps for the cells and let \(T_j\) be the inverse image of this cap. Put
\[
 C=\bigcup_{j\in U}(I_j\cap T_j),\qquad F=\frac{M}{hs}\,1_C .
 \tag{4}
\]
Every progression has constant tag. In fact write \(Mx/P=j_x+r_x\) with \(0\le r_x<1\), using the ordinary representative of \(x\). If \(x+z-2y=0\bmod P\), the integer tag residual has a representative in \((-2,2)\). Robustness leaves only the constant tag, and inside one cell \(T_j\) is a cap.

For the strengthened conclusion, fix \(B\ge1\). By averaging over translates, restrict the original cap to an interval of length \(\lfloor P/(100B)\rfloor\), then translate the intersection into that interval at zero. The new cap has density \(s\gg_B\sigma\). For each cell take a uniform translation \(v_j\) and a uniform multiplier \(k_j\) among those satisfying
\[
 \|k_j e/P\|_{\mathbb R/\mathbb Z}>2/(100B)
 \quad(1\le e\le B).
\]
A union bound excludes fewer than half the nonzero multipliers for large \(P\). Use \(T_j=\{x:k_jx+v_j\text{ lies in the short cap}\}\). Every \(T_j\) excludes all nonzero defects of magnitude at most \(B\) because an ordinary residual of three short-interval representatives has magnitude at most \(2P/(100B)\). For a physical row of defect \(e\), \(|e|\le B\), the tag residual now has representative \(Me/P-(r_x+r_z-2r_y)\). Trimming gives \((B+1)M/P\le r_x,r_y,r_z\le1-(B+1)M/P\), so the representative still lies strictly between \(-2\) and \(2\). Thus all tags coincide and the affine copy settles the row.

Here is the Fourier estimate, equally valid with the restricted multipliers. For any coefficients \(a_x\), centered sampling from one affine image satisfies
\[
 \mathbb E\left|\sum_x a_x(1_{T_j}(x)-s)\right|^2
   \ll s\sum_x |a_x|^2.                                             \tag{5}
\]
With unrestricted multipliers the diagonal covariance is \(s(1-s)\) and every off-diagonal covariance is \(-s(1-s)/(P-1)\), by transitivity on ordered distinct pairs. The common diagonal coefficient after subtracting the rank-one term is \(Ps(1-s)/(P-1)\). Conditioning on the permitted multipliers increases the nonnegative second moment by at most a factor two. Translation remains uniform after conditioning, hence all centered means still vanish.

Set \(a=M/(hs)\), and let \(Z_{j,k}\) be the Fourier coefficient at \(k\) of \(a1_{I_j}(1_{T_j}-s)\). For fixed \(k\) these are independent centered complex variables. As \(|I_j|\asymp P/M\), (5) and Parseval give
\[
 \sup_k\sum_j\mathbb E|Z_{j,k}|^2\ll\frac{M}{hPs},
 \qquad
 \sum_k\mathbb E|Z_{j,k}|^2\ll\frac{M}{h^2s}.                    \tag{6}
\]
The second estimate uses only the one-site variance. To improve the fourth moment, let \(G_j=\{|I_j\cap T_j|\le2s|I_j|\}\). By (5) and Chebyshev, \(\Pr(G_j^c)\ll M/(Ps)\). On \(G_j\), the sum of absolute values defining \(Z_{j,k}\) gives \(\sup_k |Z_{j,k}|\ll1/h\). Always \(\sup_k|Z_{j,k}|\ll1/(hs)\) and \(\sum_k|Z_{j,k}|^2\ll M/(h^2s^2)\), again by Parseval. Therefore
\[
 \sum_{j,k}\mathbb E|Z_{j,k}|^4
 \ll \frac{M}{h^3s}+\frac{M^2}{Ph^3s^5}.                         \tag{7}
\]
The good event enters only this diagonal term. Independence between different tags holds in the unconditional calculation.

Expanding the fourth power of the sum of centered independent variables, only the single-index and paired-index terms survive. The absolute sum of paired terms is at most three times the squared sum of the variances, since \(|\mathbb E Z^2|\le\mathbb E|Z|^2\). Multiply the first estimate in (6) by the sum over \(j\) of its second estimate, then combine with (7). This proves
\[
 \mathbb E\sum_k |\widehat{F-W}(k)|^4
 \ll \frac{M}{h^3s}+\frac{M^2}{Ph^3s^5}+\frac{M^2}{Ph^2s^2}.
 \tag{8}
\]
Consequently \(M/(h^3s)=o(1)\) suffices in the stated subpolynomial regime. Fix a realization no worse than the expectation. In view of (3), the zero frequency yields \(\alpha=(1+o(1))sh/M\). The triangle inequality in \(\ell^4\) at the remaining frequencies, followed by division by \(\widehat F(0)\), gives \(\|\nu_C-1\|_{U^2}=o(1)\).

## Two applications preserve the leading deficit

First use the sparse tags (2), and take a prime \(\sigma^{-2}\le M\le2\sigma^{-2}\) by Bertrand's postulate. Then \(M/(h^3s)\ll_B t^{-3/2}\), giving a robust output of density \(\gg_B\sigma^2\sqrt t\) and asymptotically minimal energy. Choosing \(M\asymp\sigma^{-8}\) in the same proof gives the weaker density \(\gg_B\sigma^5\sqrt t\).

In particular **every sufficiently large prime \(Q\)** has robust tags of density
\[
 \rho_Q\ge\exp(-O(\sqrt{\log Q})),\qquad
 Q E(U_Q)/|U_Q|^4=1+o(1).                                         \tag{9}
\]
To see this, embed a Behrend-scale integer cap on \([0,\lfloor Q/4\rfloor)\) in \(\mathbb F_Q\), and thin it to a size with logarithmic density deficit \(\asymp\sqrt{\log Q}\). The embedding has no wraparound three-term progressions. Apply the first construction at ambient prime \(Q\) with \(B=1\). Only the order of Behrend's lower bound is needed in this step. [A primary source for the required integer construction](https://arxiv.org/abs/2406.12290)

For the final lift at \(P\), choose a prime \(e^t\le M\le2e^t\) and use (9) as its tags, so \(h=M\rho_M\). Now
\[
 \frac{M}{h^3s}=\frac{1}{M^2\rho_M^3s}
 \le \exp(-t+O_B(\sqrt t))=o(1).
\]
The other terms in (8) go to zero because \(M,1/s=P^{o(1)}\). The output density is \((1+o(1))s\rho_M\ge\exp(-t-O_B(\sqrt t))\), proving (1). In fact the lifting argument only needs \(t\to\infty\), \(t=o(\log P)\). The stated narrower range contains every extremizer needed below.

## Consequence for the integer extremal problem

Let \(u_N=\log(N/r_3(N))\). Embed an extremal cap from \([0,N)\) in a prime cycle with \(2N<P<4N\). Its cyclic density has deficit \(t=u_N+O(1)\). Roth's theorem gives \(u_N\to\infty\); Behrend's construction gives \(u_N=O(\sqrt{\log N})\). Thus for **each** sufficiently large integer \(N\) there is a cyclic cap of asymptotically minimal energy with density \(\alpha_N\) satisfying
\[
 u_N\le\log(1/\alpha_N)\le u_N+O(\sqrt{u_N}).
\]
For the lower inequality, averaging an interval of length \(N\) over translates of the cyclic cap gives an ordinary integer cap of density at least \(\alpha_N\).

For example, suppose that every sequence of prime cyclic caps with \(PE(C)/|C|^4\to1\) satisfies \(\log(P/|C|)\ge(c-o(1))(\log P)^\gamma\), where \(c,\gamma>0\) are fixed. Then \(u_N\ge(c-o(1))(\log N)^\gamma\), including the same leading coefficient. Conversely every ordinary interval bound of this form already bounds cyclic caps, by taking \(N=P\) and using ordinary representatives. The reduction supplies qualitative convergence of the energy ratio. A hypothesis requiring a prescribed convergence rate, such as an error smaller than a power of the cap density, would require separate bounds. No new unconditional upper bound for \(r_3(N)\) follows solely from (1).
