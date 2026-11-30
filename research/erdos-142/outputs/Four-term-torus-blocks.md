# Four-term torus blocks and the sharp bound for a single arc

**LEAN-CHECKED.** [The sixfold lifting lemma](FourRowCommonMultiple.lean) uses the projected Euclidean ball from the existing integer construction. [The comparison of interval extremal functions](LongerProgressionComparison.lean) identifies the two library definitions at length three, and carries the three-term lower bound to every longer length. The continuum slicing and the arc theorem below have paper proofs.

**PROVED ON PAPER.** Let $T$ be a measurable subset of the planar unit torus, of Haar area $\theta>0$. Write $\|z\|$ for Euclidean distance to the integer lattice and $\rho(v)=\min_{1\le j\le3}\|jv\|$. Suppose a bounded measurable height $H:T\to[0,B]$ satisfies, whenever all four arguments belong to $T$,

$$
 H(x)+H(x+3v)-H(x+v)-H(x+2v)\ \ge\ \rho(v)^2. \tag{1}
$$

Then $\limsup_{N\to\infty}\log_2(N/r_4(N))/\sqrt{\log_2 N}\le 2\sqrt{\log_2(1/\theta)}$. One can also take a limit over a sequence of blocks whose areas approach $\theta$, even if their height bounds increase.

**Proof.** In $b$ independent planar factors set $F=\sum H$, $D_0=2b$, $r=(2N)^{-1/D_0}/12$. A slice defined by a half-open interval of width $r^2/2$ has measure at least $\theta^b/(1+2bB/r^2)$, by partitioning the height range. For any four-term row in this slice, (1) gives $\sum_i\rho(v_i)^2<r^2$. If $e_i$ is a shortest representative of a minimizing $j_i v_i$ in block $i$, then $(6/j_i)e_i$ represents $6v_i$. Together these representatives have squared Euclidean length less than $36r^2$.

For a uniform slope $\beta$ on the $D_0$-torus and each nonzero integer $D\le N$, the element $6D\beta$ is uniform. The probability that any such element has all coordinate distances less than $6r$ is at most $N(12r)^{D_0}=1/2$. Fix a slope avoiding all of them. Averaging over a uniform translation $\tau$, at least $N$ times the slice measure many integers $i\in[1,N]$ have $\tau+i\beta$ in the slice for some translation. Four selected integers in progression with positive step $D$ would violate slope avoidance. The two leading base-two logarithmic costs are $b\log_2(1/\theta)$ and $(\log_2(2N))/b$, with an additional $O_B(1+\log b)$. Rounding $b$ to the nearest positive integer to $\sqrt{\log_2(2N)/\log_2(1/\theta)}$ gives the claim for $0<\theta<1$. The area-limit statement follows by applying the fixed-block estimate first.

Two consecutive EHPS midpoint inequalities imply (1): each squared difference of the ordinary endpoint representatives is at least $\|2v\|^2$, which dominates $\rho(v)^2$. More generally the same proof works with right hand side $c\|Mv\|^2$ for fixed integer $M\ge1$ and $c>0$, by excluding multiples $MD\beta$ and changing a constant in the slice width. Such a block may have different finite-grid obstructions.

### Which local constraints survive

**PROVED ON PAPER.** For any fixed four coefficients summing to zero, a lower bound of $\rho(v)^2$ on both orientations implies (1) after rescaling the height by $(a_0+a_3)/2$. Add the two orientations. This does not require smoothness or a prescribed sign of the rescaling. On a full orbit of order three the three cyclic inequalities give $2H_i\ge H_{i-1}+H_{i+1}$ and force equality of all three heights. On an orbit of order four, adding two inequalities whose starting sites differ by two steps cancels their left sides and gives a contradiction. On an order-two orbit (1) has both sides zero. At interior half-period cousins where the height is differentiable, the near-half-period rows in the two perturbation directions force equal gradients by first-order expansion.

### The largest connected four-admissible block on a circle

**PROVED ON PAPER.** In the circle version of (1), the supremum of the lengths of admissible arcs is exactly $1/2$. The upper bound even holds when the set fills the arc up to a null set. It allows arbitrary real heights. No height regularity is used in the exclusion.

On the cyclic grid of size $2n$, $n\ge 3$, the longest admissible run of consecutive sites has exactly $n+1$ sites. Here the metric is the normalized circle metric. For the upper bound suppose sites $0,1,\ldots,n+1$ are occupied and put $U_i=H(i+2)-H(i)$. The unit-step rows starting at $0\le i\le n-2$ have left sides $U_{i+1}-U_i$, all strictly positive. One further row is

$$
                 (2,\ n+1,\ 0,\ n-1)\pmod{2n}.
$$

Its step is $n-1$, and its left side is $U_0-U_{n-1}$, which must be nonnegative. All $n$ rows with weight one therefore give a contradiction. Conversely the sites $0,\ldots,n$ admit the height $H(i)=(i/(2n))^2$. A step other than the half period has at most one possible signed ordinary increment in $[-n,n]$. The lifted row is consequently an ordinary progression, with height gap four times its squared increment in normalized units. Half-period rows alternate between the endpoints and impose zero gap.

For an arc of length $L>1/2$, take $n$ with $(n+1)/(2n)<L$. A positive-length set of translations places the whole forbidden run in the arc. Removing a null set excludes only a null set of translations, since the run is finite. Conversely ordinary squaring works on the closed semicircle by the same signed-increment argument. This settles connected fibres and leaves general disconnected blocks open. In particular it supplies no strict improvement over the inherited planar area.

**COMPUTED.** The companion checker sums all integer row coefficients and exhausts all rows of the matching half-arc witness on even cyclic grids. Run `python work/phase55_four_arc.py` from the research directory.
