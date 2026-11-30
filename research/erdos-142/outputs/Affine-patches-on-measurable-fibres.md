# Affine pieces on measurable fibres force small midpoint gaps

**PROVED ON PAPER.** Write the torus as $\mathbb T^q\times\mathbb T^k$ with $k\ge1$. Let $S$ be measurable and $h:S\to\mathbb R$ measurable and finite. For independent Haar middle $y$ and step $z$, let $F(u)$ be the unconditional mass of rows whose three sites belong to $S$ and whose signed gap $h(y-z)+h(y+z)-2h(y)$ is at most $u$.

Use representatives $t\in(0,1)^k$ for the fibre coordinate. Suppose a positive-measure set of base points $b$ has the following property. On a positive-measure subset of its occupied fibre, $h(b,t)$ agrees with some affine function $H_b+a_b\cdot t$. The intercept, slope and subset can all vary with $b$. Then, for a constant $c>0$ and all $0<u\le1$,

$$F(u)\ge c\,u^{q/2}.$$

The assertion includes unbounded finite heights and requires no sign hypothesis. When $q=0$, the conclusion is a positive mass of rows with gap exactly zero. When $q>0$, it uses the previously proved lower bound for an arbitrary measurable height on a positive-measure subset of a $q$-torus. [Measurable-tile small-gap theorem](Small-gaps-on-arbitrary-measurable-tiles.md)

## Choosing the affine functions measurably

**PROVED ON PAPER.** Take Borel versions of $S$ and the height, extending the height by zero off $S$. Changes on null sets affect neither the row masses nor the asserted almost-everywhere fibre property. Sample $k+1$ independent, uniformly distributed anchor points $t_0,\ldots,t_k$ in the unit cube. Almost every tuple is affinely independent. On that event the height values at the anchors determine a unique affine function $\ell_{b,\mathbf t}$. Its coefficients are measurable in $b,\mathbf t$ by the finite linear system for those coefficients.

Require that all the anchors lie in $S_b$ and define

$$m(b,\mathbf t)=|\{s\in S_b:h(b,s)=\ell_{b,\mathbf t}(s)\}|.$$

Assign $m=0$ for invalid or dependent anchors. This is jointly measurable by integration of the equality indicator. If any affine function agrees on a subset of mass $v>0$ in the fibre, the probability that the anchors all lie in that subset and are independent is $v^{k+1}$. Thus the set of bases in the hypothesis is exactly the measurable set on which $\mathbb P_{\mathbf t}(m(b,\mathbf t)>0)>0$. Fubini supplies a single independent anchor tuple giving positive agreement mass at a positive-measure set of bases. Fix it. This produces measurable coefficients $H_b,a_b$ and measurable agreement sections $P_b$ on these bases without any regularity of the slopes.

## A common cube and a symmetric perturbation

**PROVED ON PAPER.** Choose $\varepsilon=1/(12\cdot2^k)$. Each positive-measure $P_b$ has density greater than $1-\varepsilon$ in some dyadic cube $Q\subset(0,1)^k$, by differentiation of its indicator. Restrict its side length to less than $1/4$. There are countably many possible cubes, so one cube works for every $b$ in a measurable set $U$ of positive base measure. Let $c_Q$ be its center and put $h_0(b)=H_b+a_b\cdot c_Q$.

Fix a base row $b_-,b_0,b_+\in U$. Let $D$ be the cube centered at zero with half the side length of $Q$, and sample independent $t,s$ uniformly in $D$. The fibre sites $c_Q+t-s,c_Q+t,c_Q+t+s$ all belong to $Q$ up to boundaries. The fibre contribution beyond the base gap for $h_0$ equals

$$
(a_{b_-}+a_{b_+}-2a_{b_0})\cdot t
 (a_{b_+}-a_{b_-})\cdot s .
$$

Here one evaluates the three affine formulas before restricting to their agreement sections. The linear expression is nonpositive on at least half the configurations by the symmetry $(t,s)\mapsto(-t,-s)$. Each site has marginal density at most $1/|D|=2^k/|Q|$, since convolving a bounded probability density with another probability density cannot increase its supremum. Consequently the probability that a site misses its prescribed $P_{b_i}$ is at most $2^k\varepsilon$, and the probability of any miss is at most $1/4$. At least $1/4$ of configurations both agree with the true height and have the desired sign, independently of the three slopes.

Under the original Haar sampling of the fibre middle and step, this contributes at least $|D|^2/4$ for each base row with $h_0$ gap at most $u$. The small cube ensures the fibre rows use their ordinary coordinate representatives. Therefore

$$F(u)\ge \frac{|D|^2}{4}\,F_{U,h_0}(u).$$

For $q>0$ the measurable-tile theorem gives the result. For $q=0$ the three affine formulas coincide, and the displayed linear expression is identically zero.

## Consequences

**PROVED ON PAPER.** If $F(u)=O(u^\beta)$ for $\beta>q/2$, then for almost every base $b$ the graph of the restricted height gives zero site measure to every affine graph on its fibre. In particular its distribution on occupied sites in that fibre has no atoms. The statement applies for any fixed positive-dimensional primitive subtorus by an integer change of coordinates. It also applies to a positive-measure class of middles with the asserted upper exponent by restricting all three sites to that class before applying the theorem.

The symmetry proof controls the signed gap. For a weak height, all occupied gains are nonnegative almost everywhere, so these configurations are near-equalities. A bound with this hypothesis can still hold when individual fibres contain affine subsets of fibre measure zero.

**COMPUTED.** A rational finite-grid test checks 3,375 one-dimensional slope and hole configurations, and a two-dimensional example with three distinct slopes and six excluded sites. The observed surviving fractions are at least $8/27$ in the first test and exactly $1122/2401$ in the second. [Exact checker](../work/phase36_affine_fibres.py) · [Transcript](../work/phase36_affine_fibres.log)
