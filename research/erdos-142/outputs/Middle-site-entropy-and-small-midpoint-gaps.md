# Using different midpoint-gap exponents in the same integer construction

**PROVED ON PAPER.** Let a measurable tile $T$ in a torus have measure strictly between zero and one, and let $h$ be a bounded measurable real height on it. Sample independent Haar-uniform middle and step $Y,Z$. On rows with $Y-Z,Y,Y+Z$ all in $T$, require $g=h(Y-Z)+h(Y+Z)-2h(Y)\ge0$ almost everywhere. Partition $T$ into finitely many classes of masses θᵢ>0. Suppose the unconditional probability of a row in $T$ with middle of class $i$ and $g\le u$ is at most $C_i u^{\beta_i}$ for $0<u\le1$. The exponents may include zero, and at least one must be positive.

Let $z>1$ be the unique root of

$$\sum_i \theta_i z^{\beta_i}=1.$$

For all sufficiently large $N$ there is a constant $c>0$, depending only on the tile and the stated data, such that

$$r_3(N)\ge cN\,2^{-2\sqrt{(\log_2 z)(\log_2 N)}}.$$

In particular a planar class of mass $a$ with exponent one, alongside a class of mass $f$ with exponent zero, has effective area $a/(1-f)$. To improve a benchmark of area θ at exponent one, it suffices to exhibit $a>\theta(1-f)$ and verify the weak inequality on all row types. The example below illustrates the transfer. It gives no improvement on the best integer bound. [Transfer from a single small-gap exponent](Height-window-transfer-from-the-small-gap-distribution.md)

## Proof

**PROVED ON PAPER.** Tilt the site measure on $T$ by the density $z^{\beta_i}$ in class $i$. This is a probability measure. In $k$ independent copies let $B$ be the sum of the site exponents and $H$ the sum of the heights. Both sums have standard deviation $O(\sqrt k)$. Let $m>0$ be the mean site exponent under the tilt. By Chebyshev, with probability at least $3/4$, both $|B-km|\le C\sqrt{k}$ and $|H-\mathbb EH|\le C\sqrt{k}$ for a fixed $C$. Split the first interval into bins of width one. Some bin $[b,b+1)$ receives at least $c_0/\sqrt{k}$ of this joint tilted mass. On returning to the original Haar product measure, the sites in this bin and in the indicated height interval have mass at least $c_1z^{-b}/\sqrt{k}$, with $c_1=c_0/z$.

Let νᵢ denote the given row law restricted to middle class $i$. Integration of its sublevel bound gives

$$\int e^{-\lambda g}\,d\nu_i\le D_i\lambda^{-\beta_i}\qquad(\lambda\ge1).$$

Indeed the probability bound holds for $u>1$ upon increasing $C_i$ to at least one, and integration against λ $\exp(-\lambda u)$ gives $D_i=C_i\Gamma(1+\beta_i)$. This includes βᵢ=0 and permits an atom at zero. Put $K=\max(1,\max_i D_i/\theta_i)$.

Write $W$ for the class words whose exponent sum lies in $[b,b+1)$. Their total original site mass is at most $z^{-b}$ because their tilted mass is at most one. Split the selected height interval into bins of width $w$ and intersect each with $W$. Three sites in the same resulting set have total gap at most $2w$. In estimating their probability it suffices to impose $W$ on the middle site. Independence of the $k$ row coordinates, followed by the Laplace bound on each class word, bounds the sum of these probabilities over all height bins by

$$e^{2\lambda w} K^k\lambda^{-b}z^{-b}.$$

For large $k,N$ in the choice below use

$$w=\frac{b}{2e}\left(\frac{c_1}{N\sqrt{k}K^k}\right)^{1/b},\qquad \lambda=\frac b{2w}\ge1.$$

The probability bound is then $c_1z^{-b}/(N\sqrt{k})$. Sample an affine orbit of $N$ integer indices using a Haar-uniform slope and offset in the product torus. Every index visits with probability equal to site mass. Every increasing index progression samples the stated Haar row law, since nonzero integer multiplication on a torus preserves Haar measure and the independent offset makes its middle uniform. There are at most $N^2/4$ increasing index progressions. In each bin one can remove at most one index per surviving progression. Summing the resulting lower bounds over bins and averaging gives at least $3Nc_1z^{-b}/(4\sqrt k)$ remaining indices in total for some orbit. One bin contains at least this many divided by the number of bins. [Finite deletion and Haar upper comparison](Progression-mass-and-random-deletion.md)

Use natural logarithms temporarily. Write $b_* = \sqrt{\log N/\log z}$, and choose $k$ to be a nearest integer to $b_*/m$. Then $b=b_*+O(\sqrt{b_*})$, $w\asymp bN^{-1/b}$, and there are $O(\sqrt{k}/w)$ bins. The selected integer set has size at least a constant times $N z^{-b}N^{-1/b}$. There is no growing loss from the choice of occupied exponent bin, since

$$b\log z+\frac{\log N}{b}-2\sqrt{\log z\,\log N}
=\log z\,\frac{(b-b_*)^2}{b}=O(1).$$

This proves the displayed integer bound. When all exponents are equal there is only one exponent bin. The single-exponent proof retains an additional factor of $(\log N)^{1/4}$.

**PROVED ON PAPER.** A measurable exponent $\beta(y)$ in a fixed bounded interval $[0,B_0]$ gives the same result if the conditional row sublevel probability at almost every occupied middle $y$ is at most $C u^{\beta(y)}$, with uniform $C$. Use the root $\int_T z^{\beta(y)}\,dy=1$. The Laplace constant is now bounded uniformly by $\max(1,C)\max_{0\le t\le B_0}\Gamma(1+t)$. Integrating over middle vectors in the exponent bin replaces summation over finite class words.

## What arbitrary digit schedules can gain

**PROVED ON PAPER.** Let $W$ be any nonempty family of class words of length $k$, including words selected by arbitrary state transitions. Write $M(W)$ for their total site mass and $b(W)$ for their smallest total exponent. Then

$$M(W)z^{b(W)}\le \sum_{w\in W}\prod_{j=1}^k \theta_{w_j}z^{\beta_{w_j}}\le1.$$

This puts an exact ceiling on the tradeoff between site mass and the exponent guaranteed by every permitted middle word. It is sharp in exponential rate. The proof above produces words with $-\log M(W)=b(W)\log z+O(\log k)$. Equivalently the optimal type frequencies are $p_i=\theta_i z^{\beta_i}$. The inequality concerns the given per-class bounds. Additional information about the joint types of endpoints and middle can change the row estimate.

## Zero-gap mass at a height maximum

**PROVED ON PAPER.** In any dimension suppose θ=|T|>1/2, and let $M$ be the essential supremum of $h$ on $T$. Then the top level {$h=M$} in $T$ has mass at least $2\theta-1$. For almost every middle on it, the mass of steps giving an occupied zero-gap row is at least $2\theta-1$.

For any δ>0 choose a typical middle $y$ with $h(y)>M-\delta/2$ for which the row inequality holds for almost every step. If $x\in T$ and $h(x)<M-\delta$, its reflection $2y-x$ must lie outside $T$, up to null sets, since any occupied partner would have to exceed $M$. Reflection preserves measure. Thus {$h<M-\delta$} has mass at most $1-\theta$, and the top-level bound follows on letting δ decrease to zero. For a typical top-level middle $y$, the intersection $T\cap(2y-T)$ has mass at least $2\theta-1$, and weak nonnegativity makes both endpoints top-level almost everywhere on this intersection.

Consequently, if $C$ is the union of all positive-exponent middle classes and $F=T\setminus C$, then

$$2|C|+|F|\le1.$$

For θ>1/2 the positive classes have no zero-gap mass, so their intersections with the top level are null. For θ≤1/2 the inequality follows from $|C|\le\theta$. In particular if all circle classes have exponent at most $1/2$, then $\sum_i \theta_i 4^{\beta_i}\le1$, so this scheduling method cannot improve the ordinary half-circle coefficient. The same reflection argument applies within any subgroup coset equipped with normalized Haar measure when its restricted row law satisfies the hypotheses. An exponent for the full torus need not persist after restricting the steps to a subgroup.

## A circle example with a positive atom at gap zero

**PROVED ON PAPER.** In $T=(0,1/2)$ take $h(x)=(x-1/4)_+^2$. Every occupied modular row is ordinary and convexity gives nonnegative gap. For a middle $y>1/4$, write $v=y-1/4$ and $t\ge0$ for the absolute ordinary step. When $t\le v$ its gap is $2t^2$; when $t>v$ the gap is $t^2+2vt-v^2\ge t^2$. This gives exponent $1/2$ on a class of mass $1/4$. The other class has mass $1/4$ and exponent zero. On the open rectangle $1/16<y<3/16$, $|Z|<1/16$, every row has gap zero. Thus a single positive exponent for this height on the full tile fails.

The pressure equation is $(1+\sqrt z)/4=1$, giving $z=9$ and tilted curved frequency $3/4$. Keeping only the curved quarter gives $z=16$. The new transfer extracts a stronger integer bound from this particular degenerate height. The ordinary quadratic on the entire half-circle gives $z=4$.

**COMPUTED.** The exact checker verifies the curved step inequality on three cyclic meshes, all 255 nonempty schedules of three labels drawn from two classes, and the maximum-level conclusions on all three-valued partial heights on cyclic groups of orders 3, 5, 7 and 8. [Standard-library checker](../work/phase35_entropy_types.py) · [Transcript](../work/phase35_entropy_types.log)
