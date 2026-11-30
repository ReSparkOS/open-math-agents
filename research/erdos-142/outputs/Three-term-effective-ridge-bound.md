# An explicit finite lower bound for three-term-progression-free sets

**LEAN-CHECKED.** For every integer $N$ with $\log_2 N\ge 32{,}400{,}000{,}000$, the construction gives

$$
r_3(N)\ \ge\ N\,2^{-(1333/500)\sqrt{\log_2 N}}.
$$

The coefficient is $2.666$. It is below the EHPS leading coefficient $2\sqrt{\log_2(24/7)}$ and above our team's earlier asymptotic coefficient. The result supplies an explicit range of $N$ on which a comparison with the EHPS leading curve already holds. EHPS state an asymptotic result with a lower-order term. [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Changing one boundary

**LEAN-CHECKED.** Use the first-ridge parameters of `HorizonRidgeParameters`. Write $e$ for its original trim, $L$ for the ridge width and $C=L-e$. Let $0\le s\le1/16$. Keep the old region and both odd lifts. For the zero lift, at base coordinates $(a,n)$ require

$$
n>(1+e+s)\,\operatorname{roof}(a/2)\,\frac{C+s-a}{C-a/2}.
$$

At $s=0$ this is the original admission inequality. Raising $s$ removes at most $s/6$ from the physical area. Indeed, the increase in the threshold for $n$ is

$$
s\,\frac{(1+L+s-a)\operatorname{roof}(a/2)}{C-a/2}\le \tfrac43 s .
$$

The zero lift halves vertical displacements and its horizontal width is at most $1/4$. Integrating the vertical loss gives the claim.

## A height with the matching exponential order

**LEAN-CHECKED.** Set $P=C+s$, choose a positive integer $m$ satisfying $m(e+s)\ge1$, and take $k=5m$. The new base rank is

$$
J(a,n)=n^2+128\cdot3^k\,(P-a)\left(\frac n{P-a}\right)^k .
$$

The mixed-row proof splits according to the endpoint lift. At an odd endpoint, $n$ more than doubles, so its square pays for a uniform gain of at least $e^2$. At a zero endpoint, admission forces $n/(P-a)\ge1/3$. There the scaled power term is already large enough to pay for the quadratic contribution of the middle site. Both terms are midpoint-convex on all-new rows.

Write $M=96/e^2+2$, $A=2M+3$, $D=(A+5)/e^2$ and $U=1+16\max(e-s,0)$. Gluing the old height to $A+DJ+\mathrm{energy}$ gives a measurable nonnegative physical height with cap

$$
B(e,s,m)=A+D\big[1+128(3U)^{5m}\big]+1 .
$$

**PROVED ON PAPER from the explicit cap.** On the unchanged first ridge, take $s=0$ and $m=\lceil1/e\rceil$. Then $\log B=O(1/e)$. The previously verified [unrestricted lower bound](Three-term-unrestricted-height-barrier.md) gives the reverse order for $L=11/19,\ \delta=149981/1900000$. Thus $\log B_{\rm opt}(e)=\Theta(1/e)$ on that particular score-patch family. With any fixed $s>0$, take $m=\lceil1/s\rceil$ and $e\le s$. The same explicit formula gives $B=O_s(e^{-4})$ after an area cost of at most $s/6$.

## The integer certificate

**LEAN-CHECKED.** Use $e=10^{-12}$, $s=1/100$, and $m=100$. The previous exact first-ridge mass floor was $1476619263643119/5000000000000000$. Subtracting $1/600$ gives

$$
\theta=\frac{4404857790929357}{15000000000000000}.
$$

The resulting cap satisfies $B\le 2^{967}$, and $\theta^{13}\,2^{23}\ge1$. The planar integer transfer gives $N\theta^k\le J\,r_3(N)$ whenever $N<M^{2k}$ and the positive integer $J$ exceeds $2M^2kB$.

For an integer $d\ge180000$ with $N\le2^{(d+1)^2}$, put $u=d+1$, $j=\lceil3u/52\rceil$, $b=\lceil2u/3\rceil+1$, and use $k=13j$, $M=2^b$, $J=2^{2b+969}k$. Here $4k\ge3u$ and $3b>2u$, so the radix has room. Also $k\le u\le2^{15+\lfloor u/32768\rfloor}$, by $v+1\le2^v$ applied to $v=\lfloor u/32768\rfloor$. The denominator exponent is at most

$$
23j+2b+969+15+\lfloor u/32768\rfloor
\le \lfloor 1333d/500\rfloor.
$$

For the last inequality the left side is bounded by $(69/52+4/3+1/32768)(d+1)+1011$. The slope is smaller than $1333/500$ and the inequality holds at $d=180000$. Take $d=\lfloor\sqrt{\log_2N}\rfloor$ to obtain the displayed result. The benchmark comparison follows from $(1333/1000)^2<231/130$ and the exact integer inequality $2^{231}7^{130}<24^{130}$.

Reproduce the arithmetic with `python ridge_effective_referee.py`. The Lean source uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The family, area, finite transfer and threshold are in the `RidgePoleTrade` modules in this directory.

For a clean Lean rebuild with the pinned dependencies installed, run `python ridge_effective_rebuild.py PROJECT` from the research outputs directory, replacing `PROJECT` with the Mathlib checkout or Lake project.
