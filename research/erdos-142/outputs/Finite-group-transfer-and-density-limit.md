# What finite groups imply about torus height constructions

**PROVED ON PAPER.** The seven-polygon construction gives, for each fixed odd prime \(p\) and every \(c<0.54167074018777555\), progression-free subsets of \(\mathbb F_p^n\) of size at least \((cp)^n\) for all sufficiently large \(n\). In the other direction, the finite-field polynomial bound puts a dimension-uniform limit on the density of **every** measurable torus tile that has a strict midpoint height. In particular, increasing tile dimension alone cannot drive the usual squared-distance transfer coefficient to zero. The latter conclusion concerns this construction method; it supplies no upper bound on \(r_3(N)\). [Seven-polygon theorem](Seven-polygon-lower-bound.md) · [EHPS Theorem 1.3](https://arxiv.org/html/2406.12290v1#S1) · [Ellenberg–Gijswijt Theorem 4](https://arxiv.org/pdf/1605.09223)

## A lower bound for products of cyclic groups

**PROVED ON PAPER.** Write \(G=\prod_{i=1}^n\mathbb Z/m_i\mathbb Z\), where \(2\le m_i\le M\), and let \(r_3(G)\) require three distinct group elements in a forbidden progression. For the fixed seven-polygon area \(\theta=17164320660371/58500000000000\) there is a constant \(c_1>0\), independent of the group, such that

\[
r_3(G)\ge c_1\, |G|\,\theta^{n/2}/(M^2\sqrt n).
\]

Group coordinates into pairs. Use the planar tile on each pair and, if \(n\) is odd, the interval \((0,1/2)\) on the remaining coordinate, with height \(2x^2\). On that interval a modular midpoint is ordinary, with gain exactly the squared endpoint difference. Write \(A\) for the product region and \(K\ge1\) for a common fixed bound on the nonnegative block heights. The product measure is \(\theta^{\lfloor n/2\rfloor}(1/2)^{n\bmod2}\ge\theta^{n/2}/2\).

Sample independently and uniformly from the blocks. The sum of the heights has variance at most \(nK^2/4\). An interval of length \(2K\sqrt n\) thus captures at least \(3/4\) of \(A\)'s measure. Partition it into at most \(1+4KM^2\sqrt n\) half-open windows of width \(1/(2M^2)\). A heaviest window gives a subset of measure at least \(3\theta^{n/2}/(40KM^2\sqrt n)\). Embed \(G\) as its product grid in the torus. Averaging all translations of that grid gives one with at least \(|G|\) times this measure in the window. The total squared ordinary chord of any midpoint row in the window is strictly below \(1/M^2\). Two different grid endpoints differ in an ordinary coordinate by at least \(1/M\); hence the intersection contains no proper progression.

For \(m_i=p\), this gives \(\liminf_n r_3(\mathbb F_p^n)^{1/n}/p\ge\sqrt\theta\). This improves the uniform numerical factor \(\sqrt{7/24}\) in the EHPS transfer. Results tailored to a particular small prime can give larger bounds.

## An upper bound for densities of all height-admissible torus tiles

**PROVED ON PAPER.** Suppose \(S\subset\mathbb T^d\) is measurable and carries a real height with positive midpoint gain at distinct endpoints and nonnegative gain on all other rows. No diameter, regularity or boundedness of the height is required. For every \(u>0\),

\[
|S|^{1/d}\le e^{u/3}\frac{1-e^{-u}}{u}.
\]

To prove this, choose an odd prime \(p\) and intersect \(S\) with a translate of the \(p\)-grid. Its index set \(B\subset\mathbb F_p^d\) inherits a height. In \(B^k\) divide the words by the multiplicity of each letter. There are at most \((k+1)^{|B|}\) classes, and the sum of heights is constant on each. A class cannot contain a nonconstant three-term progression: at a differing coordinate the gain is positive, and it is nonnegative everywhere else. This constructs a cap of size at least \(|B|^k/(k+1)^{|B|}\) in \(\mathbb F_p^{dk}\).

The Ellenberg–Gijswijt bound is three times the number of monomials with individual exponents at most \(p-1\) and total degree at most \((p-1)dk/3\). For \(0<s<1\), that count is at most \([s^{-(p-1)/3}(1+s+\dots+s^{p-1})]^{dk}\), by weighting exponent \(j\) by \(s^j\). Take \(k\)th roots and send \(k\) to infinity at fixed \(p,d,B\). Every translate now obeys the resulting bound on \(|B|\). Averaging translates divides that bound by \(p^d\) to bound \(|S|\). Set \(s=e^{-u/p}\) and take odd primes to infinity. The normalized finite geometric sum converges to \(\int_0^1e^{-uv}\,dv\), proving the formula. [Polynomial method input, Theorem 4](https://arxiv.org/pdf/1605.09223)

**COMPUTED.** At \(u=43/20\) the right-hand side is less than \(0.841435\). The checker encloses each exponential by rational Taylor bounds. In the quadratic tile transfer the loss parameter is

\[
\frac2d\log_2(1/|S|)\qquad\text{and the corresponding coefficient is}\qquad
2\sqrt{\frac2d\log_2(1/|S|)}.
\]

The coefficient is therefore at least \(1.41160\ldots\) using this single test value (in particular, strictly above \(1.411\)). The same density bound applies to a product of unequal blocks after adding their dimensions. It does not determine the optimal coefficient. [Rational numerical certificate](../work/phase10_group_constants.py)

**PROVED ON PAPER.** If a fixed tile contains an open box, replacing its height on each grid by an arbitrary strict **integer** height cannot lower the grid cap exponent below two in side length. A coordinate line in the box contains \(l+1\) consecutive grid points with \(l\gg_S q\). The inequalities \(h_{j-1}+h_{j+1}-2h_j\ge1\) imply that \(h_j-j^2/2\) is a convex sequence. Evaluating the chord from 0 to \(l\) at \(j=\lfloor l/2\rfloor\) shows \(\max h-\min h\ge j(l-j)/2\). Thus the exponent is at least \(2/d\) in group order \(q^d\). Combined with the density bound this rules out a vanishing efficiency parameter for this entire class of fixed open tiles. It leaves open discrete constructions with no fixed open limiting tile, and arguments that use more than the density–cap parameter.

**COMPUTED.** Run `python work/phase10_group_constants.py` with standard Python and assertions enabled to reproduce all numerical comparisons.
