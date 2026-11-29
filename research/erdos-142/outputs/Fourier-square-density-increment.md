# An exact density increment from one Fourier square

**PROVED ON PAPER.** Let $p$ be an odd prime and let $A\subset\mathbb F_p$ have cardinality $0<K<p$ and contain no nonconstant three-term progression. Choose a uniformly random invertible affine image of $A$ and let $X_j$ be its indicator at $j$. Put $\alpha=K/p$, $\zeta=\exp(2\pi i/p)$, and

$$Z_r=p^{-1}\sum_j X_j\zeta^{rj},\qquad W=(\operatorname{Re} Z_1)^2.$$

Reweight the affine images in proportion to $W$. The conditional probability at **each** site is

$$\frac{\mathbb E[WX_j]}{\mathbb E W}=\alpha+\frac{1/p-\alpha^2}{1-\alpha}\cos(4\pi j/p).$$

In particular, if $K^2>p$, some affine image has density at least

$$\alpha+\frac{\alpha^2-1/p}{2(1-\alpha)}$$

on the fixed arithmetic progression $P=\{j:\lceil p/3\rceil\le (2j\bmod p)\le\lfloor 2p/3\rfloor\}$. It has $\lfloor 2p/3\rfloor-\lceil p/3\rceil+1$ sites. Equivalently the original set gains this density on an affine copy of $P$. All densities here use the cardinality of their actual ambient set.

### Proof

Parseval gives $\sum_r |Z_r|^2=\alpha$ and $Z_0=\alpha$. Dilations act transitively on nonzero frequencies. Consequently $v=\mathbb E|Z_1|^2=\alpha(1-\alpha)/(p-1)$. Orthogonality of characters also gives

$$\sum_r Z_r^2\overline{Z_{2r}}=p^{-2}\sum_{x+z=2y}X_xX_yX_z=\alpha/p.$$

The progression constraint gives the last equality. Every nonzero frequency has the same expectation, so

$$b=\mathbb E[Z_1^2\overline{Z_2}]=(\alpha/p-\alpha^3)/(p-1).$$

Under translation by $t$, $Z_1$ acquires the phase $\zeta^t$. In particular $\mathbb E Z_1^2=0$, and $\mathbb E[Z_1^2X_j]=\zeta^{2j}\mathbb E[Z_1^2X_0]$. Multiply the latter equality by $\zeta^{-2j}$ and average over $j$ to obtain $\mathbb E[Z_1^2X_0]=b$. Similarly $\mathbb E[|Z_1|^2X_j]=\alpha v$, using the fixed cardinality. Expanding the real square yields $\mathbb E W=v/2>0$ and $\mathbb E[WX_j]=(\alpha v+b\cos(4\pi j/p))/2$. Dividing proves the identity. On $P$ the cosine is at most $-1/2$, so weighted averaging gives the asserted affine image.

### Degree in the sum-of-squares hierarchy

**PROVED ON PAPER.** The same identity holds for an affine-invariant degree-four pseudoexpectation satisfying the Boolean equations, the vanishing of each nonconstant progression monomial, and the equation $\sum X_j=K$ with all multipliers allowed by the degree bound. Complex expressions in the proof stand for pairs of real polynomials. Every equality used in the identity has degree at most three. Degree-four positivity makes $L_W(f)=L(Wf)/L(W)$ a degree-two pseudoexpectation: for linear $g$, $Wg^2=((\operatorname{Re} Z_1)g)^2$. Boolean reduction implies that $L_W(X_j)$ and $1-L_W(X_j)$ are nonnegative. On an honest orbit the averaging argument selects an actual affine image. On pseudoexpectations it gives the displayed conditional moments.

After this step, a conditional nonconstant progression equation would require $L(WX_xX_yX_z)$, of degree five. A second squared-linear reweighting with the same positivity guarantee requires two more degrees in the original functional. Restricting to a deterministic set of sites preserves the available degree, but an affine-invariant functional has marginal $\alpha$ on every site before reweighting. A new prime-group iteration on the restricted arithmetic progression also needs control of its boundary and relative density. These are two separate issues for an upper bound on the integers.

**COMPUTED.** The standard-library checker expands $4p^2W$ in integer cyclotomic arithmetic. It retains one symbolic variable for each free triple orbit and uses the fixed-size row sum for a pair. It checks the identity at every site, for each $1\le K<p$, for $p=7,11,13,17,19,23,29,31,37$. A feasible set or pseudoexpectation need not exist for an overlarge $K$; the algebraic identity still holds on the indicated moment equations. [Exact checker](../work/phase12_increment_fourier.py)

### A sharp bound for nonnegative linear weights

**PROVED ON PAPER.** On the same honest affine orbit, let $1\le L<p$ and fix an arbitrary $L$-site target. A reweighting by an affine-linear function nonnegative on *all* Boolean configurations of cardinality $K$, and with positive expectation, increases the expected target density by at most

$$\max\left\{\frac{(1-\alpha)(p-L)}{L(p-1)},\ \frac{\alpha}{p-1}\right\}.$$

Both terms can be attained separately. The affine action is transitive on ordered pairs of distinct sites, hence the one-site and two-site moments are precisely those of a uniform $K$-subset. Conditioning on occupancy of one site *inside* the target yields the first increment. Conditioning on vacancy of one site *outside* the target yields the second. The other two choices decrease the target density.

To see these suffice, sort the coefficients of $W=c+\sum_i w_iX_i$ so $w_1\le\cdots\le w_p$ and put $\tau=w_K$. On the cardinality slice,

$$ W=\left(c+\sum_{i\le K} w_i\right)
  +\sum_{i\le K}(\tau-w_i)(1-X_i)+\sum_{i>K}(w_i-\tau)X_i. $$

Every coefficient on the right is nonnegative, including the constant because the first $K$ sites themselves form a Boolean configuration. Consequently the reweighted expectation is a convex combination of the original expectation and the single-site conditional expectations. This estimate applies even if the target has been chosen specifically for the weight. For targets occupying a fixed fraction of the group its gain is $O(1/p)$, while the one-square formula above can give a gain of order $\alpha^2$.

### Relation to existing results

The cubic Fourier count is the classical input in Roth's density-increment method. Bourgain's treatment uses localization on structured neighborhoods to continue the argument. Sjöland studied finite-degree semidefinite certificates for progression counts at fixed density, and sum-of-squares reweighting by a square is standard. The calculation here specifies one fixed square and determines its entire conditional density profile. [Bourgain, *On triples in arithmetic progression*](https://doi.org/10.1007/s000390050105) · [Sjöland, fixed-density progression counts](https://arxiv.org/abs/1408.1063) · [Barak, Kothari and Steurer, §5 on reweighting](https://www.ias.edu/sites/default/files/math/csdm/16-17/BarakKoSt_2017.pdf)
