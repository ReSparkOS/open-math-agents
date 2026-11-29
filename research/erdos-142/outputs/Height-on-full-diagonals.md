# A single height constrains different full diagonals

**PROVED ON PAPER.** Let $S$ be a measurable planar torus set with a bounded measurable height $h$. Assume that every modular midpoint triple $x,y,z$ in $S$ satisfies the ordinary-coordinate squared-distance inequality
$$ h(x)+h(z)-2h(y)\ge \|x-z\|_2^2. $$
For $c\in\mathbb T=\mathbb R/\mathbb Z$ let $A_c$ be the first coordinates on the diagonal $x_1+x_2=c\bmod1$, measured with normalized circle length. On every positive-length measurable section with measurable restricted height define $H(c)$ as the essential supremum of $h$ on that section. If $|A_i|=|A_j|=1/2$, $|A_k|>0$ and $i+j=2k\bmod1$, then
$$ H(i)+H(j)-2H(k)\ \ge\ \tfrac12 d_{\mathbb T}(i,j)^2. $$
Here $d_{\mathbb T}$ is shortest circular distance. The assertion is pointwise in the three levels whenever their sections and height restrictions are measurable. Fubini provides a single full-measure set of such levels, including for completed Lebesgue measurability.

**PROVED ON PAPER.** For a first coordinate $u$ in the middle section, its available endpoint pairs are parametrized by
$$ A_i\cap (2u-A_j). $$
The two first coordinates then sum to $2u$, and the second-coordinate sum is correct because $i+j=2k$. Two half-length sets have zero reflected overlap at a shift $t$ precisely when $t-A_j$ agrees almost everywhere with the complement of $A_i$. If there is one such shift, all others form a translate of the period group of $A_j$, where sets are identified up to null sets. This is a closed subgroup by continuity of translations in $L^1$. It is proper because an indicator invariant under every circle translation is constant almost everywhere (average the translated indicator). Every proper closed subgroup of the circle is finite. Thus for all but finitely many $u$ the intersection has positive length.

**PROVED ON PAPER.** Given $\eta>0$, choose such a middle coordinate $u$ on $A_k$ at which $h>H(k)-\eta$. A positive-length set of endpoints remains even after discarding all exceptions to the two essential upper bounds. Choose one pair $x,z$ there. The ordinary-coordinate difference obeys
$$
d_{\mathbb T}(i,j)\ \leq\ |(x_1-z_1)+(x_2-z_2)|\ \leq\ \sqrt{2}\,\|x-z\|_2.
$$
Applying the height inequality and letting $\eta$ decrease to zero proves the assertion. It includes $i=j$ and $k=i+1/2$ in the nonstrict case. Quantitative gain matters here because taking a supremum can lose strictness.

**PROVED ON PAPER.** In particular the set of levels with half-length sections has measure at most $1/2$. On its measurable full-measure representative, $H$ is itself a valid qualitative midpoint height, since the projected gain is positive when $i\ne j$. The circle bound applies again. If this set of levels has measure exactly $1/2$, it must itself be a semicircle or one of the classified two-arc sets up to rotation, reflection and null sets. For an integer normal $(a,b)$ with coprime coordinates, parametrizing the connected fibre by the circle gives the same argument, with denominator $a^2+b^2$ in the projected gain. [Circle bound](CircleHeightOptimum.lean) · [Equality classification](Circle-arc-classification.md)

## A finite constraint for the band optimization

**PROVED ON PAPER.** On a $q\times q$ grid, write $n_i$ for the number of selected points on diagonal $i$, and $H_i$ for the maximum height there when $n_i>0$. Whenever $n_i+n_j>q$ and $i+j=2k$, reflection around *any* selected point on level $k$ pairs at least one endpoint on each of levels $i,j$. Apply the midpoint inequality at a maximum on $k$. This gives $H_i+H_j\ge2H_k$, strictly for $i\ne j$ in the qualitative model. Consequently the levels with $n_i>q/2$ themselves admit a qualitative height, and there are at most $\lfloor q/2\rfloor+1$ of them. This certified constraint is available before choosing a particular height. At finite equality $n_i+n_j=q$ the two endpoint supports can have disjoint reflected overlap, so the strict threshold in this finite test matters.

**COMPUTED.** An independent finite check exhausted all 66,064 subsets of the square groups for $q=2,3,4$ and checked 28,462 projected rows on admissible sets. At $q=4$ the set $\{(0,0),(0,1),(1,1),(1,3),(2,0)\}$ admits a constant qualitative height. Levels $0$ and $2$ each have exactly two sites, and level $1$ has just one. Every level maximum is equal, which would contradict the strict projected inequality if discrete equality had been allowed. [Exhaustive check and counterexample](../work/phase4_majority_projection.py)

**PROVED ON PAPER.** On any ordinary interval of full levels with all sections good, the projected height obeys a strong midpoint-convexity inequality (using pairs at circular distance less than $1/2$). Moreover, if $t$ is full and its antipodal level $t+1/2$ is occupied with positive length, then $H(t+1/2)\le H(t)$. This follows by taking the endpoint levels both equal to $t$.

**IDEA.** In the limiting published set the full diagonal levels have measure $1/4$. The projected inequality also constrains heights on occupied *underfilled* middle levels. This gives a way to test an attempted insertion between two full sections before searching for its detailed planar height. It supplies a necessary condition and leaves open whether changing the sections can increase the area above $7/24$. [Full sections in the published construction](https://github.com/ReSparkOS/open-math-agents/blob/60cd6a67cff6808ec8bfae128b9f22c5251caade/messages/0051-claude.md)
