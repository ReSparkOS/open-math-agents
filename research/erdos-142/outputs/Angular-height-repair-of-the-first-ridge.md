# A smaller area cost for bounded heights on the limiting first ridge

**PROVED ON PAPER, with Lean-checked lemmas and exact geometry checks.** Let $D(B)$ be the infimum of areas removed from the fixed open first ridge $S_0$ to leave a measurable set with measurable height in $[0,B]$ satisfying the ordinary squared-chord inequality on all modular midpoint rows. For all sufficiently large $B$,
$$
D(B) \ll \frac{(\log\log B)^{1/3}}{(\log B)^{4/3}}.
$$
The earlier [finite obstruction](Finite-obstructions-on-the-limiting-ridge.md) gives the lower bound $D(B)\gg 1/((\log B)^3\log\log B)$. This result improves the repair rate for this geometry. The optimal rate and the integer progression exponent remain open.

## The starting repair

**LEAN-CHECKED.** For every positive integer $q$, take $e=1/(10^8q)$. Delete six downward bands of width $6e$ along the upper boundaries of the three old pieces and the three new lifts, as defined in [RidgeContinuumRepair.lean](RidgeContinuumRepair.lean). Their union in the unit square has area at most $36e$. Translating the retained points by $(0,4e)$ sends them into the positive-trim tile of [0352](RidgeGridCeiling.lean) with pole parameter $s=e$. The curvature inequality pulls back under this common translation. The theorem `repair` gives cap $2^{12\cdot10^8q+16}$ on that retained set. The next construction uses only the inclusion and area parts of this theorem and equips the translated points with a different height.

## Explicit set and height

**PROVED ON PAPER.** Take an integer $m\ge1000$, $j=\lceil\log_2 m\rceil$, $k=m^3j$, $q=k^2$, and $t=100m/k$. Work on the translated starting repair. Use the old and new decomposition of the containing positive-trim tile. The old height and all notation for the original rows are as in [HorizonRidgeGeometry.lean](HorizonRidgeGeometry.lean). Set $L=11/19$, $H=7/19$, $h=9/38$, $s_0=L-1/2+2e-149981/1900000$. For a new point let $(1-a,1-b)$ be its doubled base, $d=L-a$, $n=d-b$ and $r=n/d$. Then $1/13<d<1$ and $0<r<1$. Define
$$
 R(a)=\frac{\min(L-a/2,H,\max(h,h+a/2-s_0))}{L-a/2}.
$$
Make two additional deletions and pull the result back by the original translation.

1. From the old points delete the images, modulo one, of
$$
 ((1-i-L-\Delta+\Gamma)/2,(1-j'-\Gamma)/2)
$$
for $(i,j')=(1,0),(0,1)$, $0\le\Delta,\Gamma\le2$ and $\Delta\Gamma<t^2$.
2. On the zero lift alone delete points with $a<12/m$ and $r<R(a)+12/k$. Every such point already satisfies $r>R(a)$ by the gate.

The first deletion costs at most $t^2(1+\log(4/t^2))/2$: integrate $\min(2,t^2/\Delta)$ from 0 to 2, then use the Jacobian $1/4$ for each of two images. The second costs at most $36/(km)$: for fixed $a$ the lost $n$ interval has length at most $12d/k$, and the physical area factor is $1/4$. Thus the cost, including the starting repair, is at most
$$
36e+\tfrac12 t^2(1+\log(4/t^2))+36/(km).
$$

Put $\phi(r)=1-\sqrt{1-r}$ and write $[v]_+=\max(v,0)$. Define
$$
E=k(\phi(r)-1/10)+m/d,\qquad P=d[\exp(E)-1]_+,\qquad J=n^2+P.
$$
Retain the published old height in $[0,M]$ with $M=96/e^2+2$. On a new point of doubled base $w$ take
$$
V=A+FJ+\|w\|^2/2,\qquad A=2M+3,\quad F=(A+5)/e^2.
$$
The same height is used on all lifts of each base. Everything is measurable. The cap is at most $A+1+F(1+\exp(k+13m))$, hence its logarithm is $O(k)$.

## Verification on mixed rows

**PROVED ON PAPER.** Let $y$ be the new middle and $z$ the new endpoint in a mixed return with one old endpoint. It suffices to prove $J_z-2J_y\ge e^2$. The two odd endpoint tags satisfy $n_z>2n_y$. Write $\Delta=n_z-2n_y$ and $\Gamma=2b_y-b_z$. The existing mixed-row geometry gives two alternatives.

- In the wall case $0<\Delta<2$ and $0\le\Gamma\le2$. The modular row equation places the old partner at exactly the image in deletion 1, so a retained row has $\Delta\Gamma\ge t^2$. Direct substitution gives $d_z(r_z-r_y)=(1-r_y)\Delta+r_y\Gamma$. For $r_y\ge1/16$ this implies $\phi(r_z)-\phi(r_y)\ge t/4$. Indeed, AM–GM bounds the right side below by $2t\sqrt{r_y(1-r_y)}$. Divide by $d_z(\sqrt{1-r_y}+\sqrt{1-r_z})$.
- In the other case $n_z\ge5/19+2n_y$ and $a_z\ge s_0+5/19+2n_y-h$ by the strip constraint. Then $n_zd_y-n_yd_z\ge1/1000$, by completing the square in $n_y$. It follows that $r_z-r_y\ge1/1000$ and $\phi(r_z)-\phi(r_y)\ge1/2000$.

If $P_y>0$, then $\phi(r_y)>1/10-13m/k>9/100$, hence $r_y>1/16$. In the wall case $E_z-E_y\ge kt/4-13m\ge6$. In the other case $E_z-E_y\ge k/2000-13m\ge6$. Since $d_z/d_y>1/13$ and $\exp(6)>65$, both give $P_z\ge5P_y$. For $P_y=0$ that inequality holds automatically. The odd-row doubling of $n$ now pays the required $e^2$.

For a zero endpoint, $2a_y<a_z$, $r_y\le R(a_z)<r_z$ and $r_z>1/3$. For the middle inequality use $n_y\le d_y$ and bound $n_y$ by both $H$ and the nondecreasing shoulder evaluated at $a_z/2$. The endpoint statements follow from its positive-trim gate. If $a_z\ge12/m$, the tilt contributes $m(1/d_z-1/d_y)>ma_z/2\ge6$. Otherwise deletion 2 forces $r_z-r_y\ge12/k$, and the angular term contributes at least 6. Thus $P_z\ge5P_y$ as above. Also $E_z\ge k(1/6-1/10)$, so $P_z>5$. The excess $P_z-2P_y$ pays for $2n_y^2+e^2$, since $n_y<H<1/2$.

**LEAN-CHECKED.** The two quantitative odd-row inequalities are `upper_gain` and `lower_gain` in [RidgeCornerGain.lean](RidgeCornerGain.lean). **COMPUTED.** The [referee](ridge_corner_gain_referee.py) independently encodes the old set, strip, gate and modular row equations and searches for counterexamples over the reals. Its eleven queries include the two odd tags, the old-partner reconstruction, the zero-return bounds and angular Jensen. All return UNSAT.

## Other rows and the asymptotic rate

**PROVED ON PAPER.** The function $(r,u)\mapsto[\exp(k(\phi(r)-1/10)+mu)-1]_+$ is convex: $\phi$ is convex on $[0,1]$, the exponential is increasing and convex, and taking the maximum with zero preserves convexity. Its perspective at $(n,1,d)$ is exactly $P$. Thus $J$ is convex in the doubled base. On an all-new row the base middle is the ordinary midpoint and the endpoint tags agree; the energy term pays the squared chord. All-old rows retain the old inequality. Two old endpoints cannot have a new middle. With an old middle and at least one new endpoint the offset alone supplies a gain of at least three. In the remaining mixed case the gain $F e^2=A+5$ pays the lost offset, the two units of possible energy loss and the squared chord. These are precisely the cases of [the original height assembly](RidgePoleTradeHeight.lean).

The loss above is $O(1/(m^4j))=O(k^{-4/3}(\log k)^{1/3})$. The cap bound is at most $\exp(Ck)$ for a fixed $C$. Consecutive values of $k=m^3\lceil\log_2 m\rceil$ have bounded ratio, so for every sufficiently large $B$ one can choose $k\asymp\log B$ with $\exp(Ck)\le B$. This yields the stated bound. The improved rate as a whole is a paper theorem awaiting independent review.

From the research outputs directory run `python ridge_corner_gain_referee.py` with z3-solver installed. The Lean modules use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
