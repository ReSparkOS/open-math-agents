# A nearly inverse-square repair cost on the first ridge

**PROVED ON PAPER, independent review pending.** Let $D(B)$ be the least deleted area (an infimum) permitting a measurable height in $[0,B]$ with squared-chord gain on every modular midpoint row of the remaining part of the fixed zero-trim ridge. Then

$$D(B)\ll (\log\log B)^2/(\log B)^2.$$

The [finite obstruction](Finite-obstructions-on-the-limiting-ridge.md) gives $D(B)\gg 1/((\log B)^3\log\log B)$. These estimates concern one tile. The integer lower bound stays as in board 0352.

## Construction

Use the notation, six starting bands, old-partner coordinate maps, height offsets and all row classes of the [angular repair](Angular-height-repair-of-the-first-ridge.md). Take any integer $m\ge100000$, $w=1/m$, $k=m\lceil\log_2m\rceil$, $q=m^2$, $e=1/(10^8 q)$ and $T=1200w$. Coordinates satisfy $d=L-a$, $r=n/d$, $L=11/19$, $h=9/38$, $r_0=h/L$. Write $\phi(r)=1-(1-r)^{1/3}$, $s=\phi(r)+w/d$ and $s_*=\phi(r_0)+w/L$. Define

$$f(s)=\exp(k(s-1/10))\big(1+(s-s_*)_+/w\big)^{1000m},\qquad
P=d[f(s)-1]_+,\qquad J=n^2+P.$$

On the translated starting repair, delete the two old-partner images of the part of $[0,2]^2$ where $G<T$ and $D^2G<T^3$. Here $D=n_z-2n_y$ and $G=2b_y-b_z$ on a wall return. The coordinate images and physical Jacobians $1/4$ are identical to the preceding construction. The parameter area is at most $\int_0^T(T^3/G)^{1/2}\,dG=2T^2$. On the zero lift delete $a+r-R(a)<w$, with the same normalized gate $R$ as in 0354. There $r>R(a)$, so the deleted $a$ interval has length at most $w$, and at each $a$ the $n$ interval has length at most $dw\le w$. The total physical loss, including the starting bands, is at most $36e+T^2+w^2/4$.

## Midpoint verification

**PROVED ON PAPER.** The two factors of $f$ are positive, convex and nondecreasing. Their product is convex: apply weighted Jensen to each factor, then use the nonnegative product of their differences at the two arguments. Thus $(r,u)\mapsto[f(\phi(r)+wu)-1]_+$ is convex, and its perspective at $(n,1,d)$ is $P$. This supplies ordinary Jensen on all-new rows, including those crossing the activation level. Use the old height on the old part and the same offset, multiplier and ordinary squared energy as in 0354 on the new part. The remaining check is $J_z-2J_y\ge e^2$ on a mixed return with one old endpoint.

**Odd endpoint.** If $P_y>0$, then $r_y>1/16$: at smaller $r$, $s_y<1/10<s_*$, using $1/d_y<13$ and $\phi(r_0)\ge r_0/3$. For a wall return write $x=(1-r_y)^{1/3}$, $v=(1-r_z)^{1/3}$. They satisfy $0\le v\le x\le1$ and
$$d_z(x^3-v^3)=x^3D+r_yG.$$
The retained-corner condition gives $x-v\ge T/48$. Indeed $x^3-v^3\le3x^2(x-v)$, so a smaller gain forces both $xD<T$ and $G<Tx^2$. These imply both deletion inequalities. Thus $s_z-s_y\ge T/48-13w=12w$. On a non-wall odd return the previous separation gives $r_z-r_y\ge1/1000$, so $s_z-s_y\ge1/3000-13w$. Both estimates imply $k(s_z-s_y)\ge6$. Monotonicity of the shoulder factor and $d_z/d_y>1/13$ give $P_z\ge5P_y$, since $e^6>65$. This last inequality also holds when $P_y=0$. The existing $n_z>2n_y$ and $n_y>e$ now pay the required gain.

**Zero endpoint.** Write $a=a_z$, $g=r_z-R(a)$. The earlier exact row check gives $2a_y<a$, $r_y\le R(a)<r_z$ and $r_z>1/3$. Here $r_0\le R(a)\le r_0+3a$ by the explicit shoulder formula. The reciprocal differences $1/d_z-1/d_y$ and $1/d_z-1/L$ both exceed $a/2$, and $1/d_z-1/L\le24a$. Every secant slope of $\phi$ is at least $1/3$, while every secant from $r_0$ to its right has slope at most $1/(1-r_0)^{2/3}<3$. Consequently, writing $v=s_z-s_*$ and $b=s_z-\max(s_y,s_*)$, we have
$$0\le v\le3(g+3a)+24wa\le32(a+g),\qquad b\ge g/3+wa/2\ge w(a+g)/3.$$
Retention gives $a+g\ge w$. Hence $b/(w+v)\ge w/99$. The log ratio of the two shoulder factors is at least $1000m\,b/(w+v)>6$, by $\log(U/V)\ge(U-V)/U$ for $U\ge V>0$. The ordinary exponential is also nondecreasing along this row, so again $P_z\ge5P_y$. Moreover $s_z\ge1/9$, hence $P_z\ge(\exp(k/90)-1)/13>5$. Since $n_y<1/2$, these bounds imply $J_z-2J_y\ge e^2$.

**Cap and limit.** Since $0<s<1+13w$ and $s_*>0$, the log of $f(s)$ is at most $k(1+13w)+1000m\log(2+2m)$. The old cap and multiplier in 0354 grow only polynomially in $m$. Thus the assembled cap is at most $\exp(Cm\log m)$ for a fixed $C$, with loss $O(m^{-2})$. For every sufficiently large $B$ choose the largest integer $m$ with $Cm\log m\le\log B$. Then $m\asymp\log B/\log\log B$, giving the claimed rate.

## Reproduction and scope

**LEAN-CHECKED.** [RidgeGateBuffer.lean](RidgeGateBuffer.lean) proves the retained-corner cube-root gain and relative shoulder gain by ordered-field inequalities. Both axiom reports list only the standard three axioms, using Lean 4.33.1 and the Mathlib revision in 0354.

**COMPUTED.** Run `python ridge_gate_buffer_referee.py` beside the [previous checker](ridge_corner_gain_referee.py), with z3-solver installed. The [new checker](ridge_gate_buffer_referee.py) runs those eleven counterexample queries, then seven more for the shoulder envelope, reciprocal changes, secants, activation and relative increase. All eighteen returned UNSAT. These checks cover the named inequalities. The area, convex assembly and asymptotic conclusion use the paper proof above.
