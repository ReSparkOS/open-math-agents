# Two obstructions to filling the rising seam

Let $T(X)=(13/50)(1+X-2(191/300))$, $\eta=10^{-8}$ and $x_*=197089060000057/257640000000000$. Fix $1/2<X<x_*$. On this part of the Horizon seam the existing 00 sheet contains all bases $(X,Y)$ with $\eta<Y<T(X)$. Write $u=T(X)-Y$ for distance below the roof and $g_X(u)=H(00(X,Y))-B$, where $B$ bounds the height on the retained old set. The physical lifts are $ij(w)=(w+(i,j))/2$. The arguments permit an entirely new choice of the 00 heights.

**LEAN-CHECKED — all smaller deficits are available.** If the 10 lift is added at deficit $u$, weak Jensen forces

$$
  2g_X(v)\le g_X(u)\qquad (0<v<u/2).
$$

First, the two modular rows with equal endpoints force the 10 and 00 heights at the starting base to agree. For the mixed row take $Y=T(X)-u$, $Z=T(X)-v$, and the retained old endpoint $o=((1+X)/2,Z-Y/2)$. Its 10 partner at $(X,Y)$ has the 00 point at $(X,Z)$ as a modular midpoint. The surplus of $o$ above the old tilted cutoff is exactly $u/2-v$. The remaining three inequalities place it in the third original trapezoid. Both 00 points belong to the first actual upper trapezoid. [Lean theorem](HorizonTierOrbit.lean)

With $u_{n+1}=u_n/4$, $k$ successive occupied 10 sites give $2^k g_X(u_k)\le g_X(u_0)$. The same one-step inequality applies to any sequence satisfying $2u_{n+1}<u_n$. In particular, if $g_X\ge\varepsilon>0$ everywhere on the fibre, **the 10 sheet cannot accumulate at the roof**, even if the upper heights have no upper bound. An accumulation would allow an infinite sequence of occupied sites with successive deficits less than half the previous one. The checked declarations are `orbit_contraction`, `arbitrary_vertical_step` and `no_halving_sequence`. The extraction of a sequence from accumulation is the elementary choice argument just given.

**PROVED ON PAPER — sharp missing fraction for these one-dimensional constraints.** Suppose the 10 section is measurable and $0<\varepsilon\le g_X(u)\le M$ on the entire 00 fibre. Put $q=\lfloor\log_2(M/\varepsilon)\rfloor$. Then, in **every** interval $0<u<D\le T(X)-\eta$, the missing fraction of the 10 sheet is at least $2^{-q}$.

For $0<\lambda<1/2$ and $\lambda D<d<D$, consider the levels $d,\lambda d,\lambda^2 d,\ldots$. If $q+1$ of these levels are occupied, join the selected levels in decreasing order and follow the last one by a smaller 00 site. The one-step inequality gives $2^{q+1}\varepsilon\le M$, a contradiction. Hence the sum of the weights $\lambda^j$ on occupied levels is at most $1+\cdots+\lambda^{q-1}$, interpreted as zero for $q=0$. Integrating $d$ from $\lambda D$ to $D$, the substitution $u=\lambda^j d$ counts the occupied length once. That length is at most $D(1-\lambda^q)$. Let $\lambda$ increase to $1/2$.

Sharpness here concerns the one-dimensional inequalities alone. Keep precisely $D/2^q<u<D$ on the 10 sheet. Set $g=\varepsilon$ on the omitted interval and $g=2^j\varepsilon$ for $2^{j-1}D/2^q<u\le 2^jD/2^q$, $j=1,\ldots,q$. At an occupied site, passage to less than half its deficit takes the height down by at least a factor of two. The example uses just the allowed range $[\varepsilon,M]$. Admissibility for all planar rows is a separate condition.

**LEAN-CHECKED — two fibres with zero tier gap.** Assume instead the original inequality $H(x)+H(z)-2H(y)\ge\|x-z\|^2$ on every modular row. On $3/5\le X\le7/10$ it suffices to assume $H(00)\ge B$, allowing equality. At most one vertical in that interval can have 10 sites accumulating at its roof.

Indeed, consider two distinct such coordinates and alternate occupied sites between them, selecting each new roof deficit less than half the preceding one. If the two coordinates are $X,W$, the old partner for a step is now $o=(W+(1-X)/2,Z-Y/2)$. It has the same positive clearance $u/2-v$. The horizontal separation of the two physical endpoints is exactly $W-X$, so their squared chord is at least $a=(W-X)^2>0$. Writing $g_n=H(00_n)-B$ gives $2g_{n+1}+a\le g_n$. Consequently $g_n+a$ halves at each step although it is always at least $a$. This contradiction works for any height, including unbounded functions, subject to the stated ordering and chord inequality. The theorem `alternating_chord` checks the row, actual finite-trapezoid membership and contraction for any such separated sequence. [Lean certificate](HorizonTierOrbit.lean)

These conclusions price near-roof occupation. Individual 10 sites away from the roof under reoptimized 00 heights remain open.

