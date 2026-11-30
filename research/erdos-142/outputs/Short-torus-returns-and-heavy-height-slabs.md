# Short torus returns bound the mass of even the heaviest height slab

**PROVED ON PAPER.** Consider the following way to construct progression-free integers. Sample a measurable tile along an affine torus orbit, keep points in one or several height windows, and exclude every possible progression step by its torus distance. If typical coordinate sections of the tile have at most exponentially many interval components in its dimension, this argument can certify average density at most $\exp(-c\sqrt{\log N})$. The heights, dimension, slope, windows and tile may all depend on $N$. The bound applies to the actual mass of the heaviest windows, regardless of how sharply the heights concentrate.

## Several heights and length scales

Let $N\ge4$, $P=\lfloor(N-1)/2\rfloor$, $m=\lfloor P^{1/d}\rfloor$ and $S\subset[0,1)^d$. Take measurable, bounded real heights $h_i$ on $S$, norms or seminorms $\nu_i$ on $\mathbb R^d$, and nondecreasing $\phi_i:[0,\infty)\to[0,\infty)$ with $\phi_i(0)=0$. Whenever $x+z=2y$ modulo one, assume

$$h_i(x)+h_i(z)-2h_i(y)\ \ge\ \phi_i(\nu_i(x-z)),$$

using ordinary representatives on the right. Write $U\subseteq S$ for any measurable subset of the simultaneous windows $v_i\le h_i\le v_i+w_i$. Suppose one slope $b\in\mathbb T^d$ satisfies

$$
 \text{for each }1\le j\le P\text{ there is an }i\text{ with }
 \phi_i\!\left(\inf_{z\in\mathbb Z^d}\nu_i(2jb-z)\right)>2w_i. \tag{1}
$$

All affine offsets then give progression-free visit sets in $[N]$. A progression with spacing $j$ would have endpoint difference $2jb$ and height gain at most $2w_i$.

For coordinate $k$, suppose almost every line section of $S$ is covered, up to null sets, by intervals **contained in the section**. Let $K_k$ bound the integral, over the other $d-1$ coordinates, of the number of intervals in these covers. They can be taken disjoint whenever the sections are open. Put $K=\max_k K_k$. Then

$$\boxed{\quad |U|\le \frac{2dK}{m}.\quad} \tag{2}$$

Partition the torus into $m^d$ equal boxes. Two of $0,2b,\ldots,2Pb$ occupy one box. Their difference has a representative $u$ for some $2jb$ with $\|u\|_\infty<1/m$. Use the separating index $i$ supplied by (1) for this particular $j$, and take $k$ maximizing $\nu_i(e_k)$. The triangle inequality gives $\nu_i(u)\le d\nu_i(e_k)/m$. Thus any coordinate chord of length at least $d/m$ along $e_k$ has cost strictly exceeding $2w_i$.

On each covered interval the restriction of $h_i$ is midpoint convex and bounded, hence convex on its interior. For completeness, at an interior point $a$ with a ball of radius $r$ in the interval, bound the height there above by $C$. Dyadic interpolation at $a$ and $a+2^s t$ gives $h_i(a+t)-h_i(a)\le2^{-s}(C-h_i(a))$ whenever $2^s|t|<r$. Reflection about $a$ supplies the lower bound. Continuity extends the dyadic inequality to all interpolation parameters. The inverse image of a height window now consists of at most two intervals, since both its upper sublevel and its strict lower sublevel are intervals. No window interval can have length above $d/m$, by applying the midpoint inequality to two of its points and their middle. Integrating gives (2). This step permits any number of scales in (1) and compares only one window at the short return.

**PROVED ON PAPER.** Suppose additionally that $S$ carries a height with strictly positive gain at distinct endpoints and nonnegative gain at coincident endpoints. The finite-field density bound gives $|S|\le\rho^d$ with $\rho=0.841435$. Put $\lambda=-\log\rho$. If $K\le e^{Ad}$ with fixed $A\ge0$, then

$$
\log(1/|U|)\ \ge\
\max\{\lambda d,\ (\log N)/d-(A+\log16)d\}
\ \ge\ \frac{\lambda}{\sqrt{\lambda+A+\log16}}\sqrt{\log N}.
$$

Indeed $m\ge P^{1/d}/2$, $P\ge N/4$ and $16d\le16^d$. If the next construction of this type attains $|U|=\exp(-o(\sqrt{\log N}))$, it must have $d=o(\sqrt{\log N})$ and $\log K\ge(1-o(1))(\log N)/d$. This quantifies the fragmentation needed from a growing local alphabet. The density input uses an earlier product-grid argument and the finite-field polynomial bound. [Tile-density argument and rational constant](Finite-group-transfer-and-density-limit.md) · [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

## A sharp two-dimensional bound for the squared Euclidean chord

**PROVED ON PAPER.** Let $D$ be a bounded convex planar region and $f$ a bounded measurable height whose ordinary midpoint gain is at least $\|x-z\|_2^2$. Then for every $s$ and $w\ge0$,

$$
 \big|\{x\in D:s\le f(x)\le s+w\}\big|\ \le\ \frac{\pi}{2}\,w. \tag{3}
$$

The constant is attained on a sufficiently large disk by $f(x)=2\|x\|^2$. A convex region of zero area contributes nothing. Otherwise discard its boundary and take the lower-semicontinuous convex closure of $f$ on the compact closure of $D$. This agrees with $f$ on the interior, by the local dyadic continuity argument above. The same construction for $f-2\|x\|^2$ is convex because its midpoint gain is nonnegative. Subtracting the continuous quadratic commutes with taking the closure. Let $x_0$ minimize the extended $f$.

On each ray $x=x_0+ru$, write $g(r)=f(x)-2r^2$. This is convex, since translating the quadratic changes it by an affine function. For $0<\tau<1$, minimality gives

$$
 f(x_0)\le f(x_0+\tau r u)
 \le (1-\tau) f(x_0)+\tau g(r)+2\tau^2r^2 .
$$

Letting $\tau\downarrow0$ after division by $\tau$ shows $g(r)\ge g(0)$. A convex function with its minimum at the left endpoint is nondecreasing along the ray. Thus two window radii $r\le R$ satisfy $2(R^2-r^2)\le f(x_0+Ru)-f(x_0+ru)\le w$. Integrating $r\,dr\,d\theta$ on the rays proves (3), including when $x_0$ lies on the boundary.

**LEAN-CHECKED.** The radial growth and squared-radius width inequalities were kernel-checked on the closed radial segment. The extension to the boundary and polar integral in (3) are proved above. [Lean certificate](RadialSlabWidth.lean) · [Pinned compilation log](../work/phase20_radial_slab_lean.log)

## Product tiles and the integer construction

**PROVED ON PAPER.** Take a product of at least two measurable admissible tiles of dimensions at most $b_0$, where $b_0$ is fixed. In one coordinate of each of two distinct blocks assume the interval-cover integral is at most $K_0$, fixed. The total dimension is $d$. Use a single bounded measurable height on the product with gain at least the ordinary squared Euclidean chord, and a width $w$ certified by (1). Every height slab has measure at most

$$
 \frac{\pi d K_0^2}{4m^2}\,\rho^{d-2b_0}. \tag{4}
$$

The short return above has squared Euclidean length less than $d/m^2$, so $2w<d/m^2$. Slice along the two chosen coordinates. In each resulting plane the section is covered by rectangles, with count the product of the two interval counts. Every other block must be occupied. Integrating (3) first over the rectangles and then over the remaining coordinates gives (4); the unselected block densities multiply and their dimensions sum to at least $d-2b_0$. The product height need not be a sum of block heights.

Writing $x=\sqrt{2\log P/\lambda}$, the right side of (4) is at most a constant depending only on $b_0,K_0$ times

$$
 (1+\sqrt{\log N})\,\exp\!\left(-2\sqrt{2\lambda\log P}\right).
$$

Indeed $m^{-2}\le4P^{-2/d}$, and $\lambda d+2(\log P)/d-2\sqrt{2\lambda\log P}=\lambda(d-x)^2/d$. For $d\le2x$ the prefactor $d$ is at most $2x$; for $d>2x$ its product with the excess exponential is at most $\sup_{r>0} r e^{-\lambda r/4}$. Replacing $P$ by $N$ inside the square root changes this asymptotic bound by a bounded factor.

The expected number of visits for a uniform offset is exactly $N|U|$. These estimates bound the guarantee delivered by the offset averaging step, even with a window chosen to maximize its actual mass. A construction based on exceptional offsets, removing selected bad differences, or a test using which chords are actually realized at short returns has a different hypothesis from (1). The argument gives no upper bound on unrestricted $r_3(N)$. [EHPS, original torus construction](https://arxiv.org/abs/2406.12290)
