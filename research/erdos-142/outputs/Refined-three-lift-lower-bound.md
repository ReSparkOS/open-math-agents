# A planar tile of area 0.29300872538 and a lower bound for three-term-progression-free sets

**PROVED ON PAPER + COMPUTED.** There is an explicit planar set of area

\[
\theta=\frac{11866853377853}{40500000000000}
=\frac7{24}+\frac{54353377853}{40500000000000}
\]

and a bounded height whose gain on every modular midpoint row is at least the squared Euclidean distance between the ordinary endpoint representatives. It gives

\[
r_3(N)\ \ge\ N\,2^{-(2\sqrt{\log_2(1/\theta)}+o(1))\sqrt{\log_2 N}} .
\]

**COMPUTED.** The coefficient is \(2.66156680788856\ldots\), compared with \(2.66653901427566\ldots\) for the published \(7/24\) tile. The exponent is still proportional to \(\sqrt{\log N}\). This supplies a strict improvement to the specified EHPS lower bound. The true order of \(r_3(N)\), the full Erdős problem, and priority relative to other work are separate questions. [EHPS](https://arxiv.org/html/2406.12290v1#S4) · [Erdős Problem 142](https://www.erdosproblems.com/latex/142)

## Construction

**PROVED ON PAPER.** All coordinates are ordinary representatives in \((0,1)^2\), and polygon edges are omitted. Let \(\epsilon=10^{-6}\), \(\eta=1/60000\), \(c=5/4\), \(B=2c-1=3/2\), \(L=2-B=1/2\), \(h=1/3\), and \(C=9/16\). For \(p=(x,y)\) put \(s_p=x+y\). The old set \(P\) consists of the following three polygons, each intersected with \(s_p<c\).

| Polygon | Inequalities |
| --- | --- |
| Lower | \(x>1/2,\quad 2/3<s_p<7/6\) |
| Upper right | \(x>1/2,\ y<1/2,\quad s_p>7/6+\epsilon\) |
| Upper left | \(x<1/2,\ y>1/2,\quad s_p>7/6+\epsilon,\quad 2x+y>3/2+\epsilon\) |

For \(v=(v_x,v_y)\in(0,1)^2\) put \(a=1-v_x\), \(b=1-v_y\), \(n=v_x+v_y-B\). Thus \(a+b+n=L\). Let \(V=\{v:\eta<n<h\}\). Each coordinate of \(V\) is in \((1/2+\eta,1)\). For every \(v\in V\) add \(q=(v+i)/2\) for both \(i=(1,0),(0,1)\). Also add \(q=v/2\) whenever

\[
 a>1/100,\qquad n>1/3-(7/25)a .
\]

Call the three new polygons \(Q\), and set \(S=P\cup Q\). The two one-bit lifts replace nearly the whole cap removed from the old tile. The zero-bit lift adds points outside it.

![The planar tile and the base region for its additional lift](Refined-three-lift-tile.png)

**COMPUTED.** The areas of the polygons in order are \(7/36,\ 437494000009/18000000000000,\ 312495500009/18000000000000,\ 266646667/9600000000,\ 266646667/9600000000,\ 218183/162000000\). Their interiors are disjoint and their sum is \(\theta\). [Exact polygon and carry certificate](../work/phase9_refined_three_lift.py)

## The return inequalities

**PROVED ON PAPER.** Two old points cannot sum to \(v\in V\) on the torus. A coordinate wrap gives total ordinary endpoint level at least \(B+n+1>2c\). With no wrap there must be an upper-left point because two right points exceed one in the first coordinate. The other endpoint then gives total level above \(7/6+2/3=11/6=B+h\). In particular \(P\) is disjoint from \(Q\).

Consider a row \(p+q\equiv 2r\) with \(p\in P\) and \(q,r\in Q\). Subscripts on \(a,b,n,v\) indicate the base point of a lift. Define \(f=n/(C-a)\).

**One-bit endpoint.** As \(s_q=c+n_q/2\), the only representative consistent with \(2/3<s_p<c\) is \(s_p=c+n_r-n_q/2\): the candidate shifted down by one is below \(c+h-1=7/12\), and the one shifted up exceeds \(c-h/2+1=25/12\). Thus \(d=n_q-2n_r=2(c-s_p)>0\). For \(q\) with tag \((1,0)\), the unwrapped second coordinate of \(v_r-q\) is in \((0,1)\). The level calculation requires exactly one wrap, so the first coordinate wraps. This gives

\[
p_x=1-a_r+a_q/2>1/2,\qquad p_y=1/2-b_r+b_q/2 .
\]

For tag \((0,1)\) the coordinates exchange roles. If \(p\) is in either upper polygon, its two coordinates straddle \(1/2\). For tag \((1,0)\) this forces \(b_q<2b_r\). For tag \((0,1)\) it is the wrapped second coordinate that gives \(b_q<2b_r\). This inequality holds for both tags in the upper case, and \(a+b+n=L\) gives \(2a_r-a_q<L+d\).

Write \(s=n_r\) and \(E=n_q(C-a_r)-s(C-a_q)\). Then \(f_q/f_r=1+E/[s(C-a_q)]\). For an upper old point,

\[
E=s(C-2a_r+a_q)+d(C-a_r)>s(C-L)+d(C-a_r-s)\ge s(C-L).
\]

For a lower old point \(d>1/6\), \(C-a_r>C-L+s\) and \(C-a_q<C\). Hence

\[
E>(2s+1/6)(C-L+s)-Cs
=2s^2-\tfrac{13}{48}s+\tfrac1{96}\ \ge\ \tfrac{23}{18432}.
\]

The last inequality follows by completing the square. The two cases give lower bounds \((C-L)/C\) and \(23/(18432hC)\) on \(f_q/f_r-1\).

**Zero-bit endpoint.** Here \(p=v_r-v_q/2\) in ordinary coordinates. Each coordinate of the difference is between zero and one, and its level is less than \(B/2+h=13/12\). Thus \(p\) belongs to the lower polygon. Its first coordinate \(1/2-a_r+a_q/2>1/2\) gives \(a_q>2a_r\). With \(m=7/25\), the patch condition implies

\[
\frac{f_q}{f_r}>
\frac{(1-ma_q/h)(C-a_q/2)}{C-a_q}
=1+\frac{(1/2-Cm/h)a_q+(m/2h)a_q^2}{C-a_q}.
\]

Since \(a_q>1/100\), this ratio exceeds \(1+\delta\), where \(\delta=(1/2-Cm/h)/(100C)=11/22500\). Both lower bounds for the one-bit case also exceed \(\delta\).

## Explicit height and transfer

**PROVED ON PAPER.** Set \(k=10000\) and \(J(v)=(C-a)f^k\). On a mixed return row,

\[
\frac{J(v_q)}{J(v_r)}>
\frac{C-L}{C}(1+\delta)^k
\ \ge\ \frac19\sum_{j=0}^6 {10000\choose j}(11/22500)^j
>5/2.
\]

For all-new rows, \(v_x+v_z-2v_y\) is integral. The coordinates range over an interval of width less than \(1/2\), so the vector vanishes. The endpoint tags agree by parity. The ordinary chord of the endpoints has squared length \(\|v_x-v_z\|^2/4\). At the ordinary base midpoint the value of \(f\) is the weighted average of its endpoint values with weights \(C-a\). Jensen's inequality for \(t^k\) therefore gives nonnegative gain for \(J\).

Use \(H_P=24\epsilon^{-2}s_p^2+6(x\bmod(1/2))^2\) and \(M=100\epsilon^{-2}\) on the old set. Put \(J_*=\eta^k/C^{k-1}\), \(A=2M+3\) and \(D=2(A+5)/J_*\). Set

\[
H(q)=A+D J(v_q)+\tfrac12\|v_q\|^2\quad(q\in Q).
\]

The old height satisfies the EHPS inequality on its three polygons. The new height is bounded since \(J_*\le J\le h^k/(C-L)^{k-1}\). A new endpoint and an old middle have gain at least \(A-2M=3\). Two old endpoints cannot have a new middle. For a mixed return with new middle the rank gain contributes more than \(A+5\) before subtracting the constant \(A\) and at most two in quadratic losses. On an all-new row the quadratic term gives the exact squared chord and the rank has nonnegative gain. These cases prove the stated inequality, including repeated endpoints. [Published old-height proof](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER.** On side-\(q\) grids the integer height \(\lfloor2q^2H\rfloor\) has cap \(O(q^2)\), exponent one in the planar order \(q^2\). Distinct endpoints have squared distance at least \(1/q^2\), and rounding loses less than two in the gain. Applying the product, height-slice and affine transfer to this fixed tile gives the displayed integer bound at the top. The proof of that transfer uses only the bounded height, ordinary squared-distance gain and tile area. [Detailed integer transfer](Three-lift-planar-lower-bound.md#transfer-to-the-integers)

## Independent checks

**LEAN-CHECKED.** Lean 4.33.1 verified that the actual six-polygon set is measurable and admits a bounded measurable height paying the full ordinary squared endpoint distance on every modular midpoint row. The final theorem includes the explicit old EHPS height and has no unproved height or geometry assumptions. The exact area and the passage to integers are separate claims. To reproduce the whole module chain, run `bash work/phase9_check_refined_height.sh` inside the pinned Mathlib project, or pass the parent directory of the pinned `formal/` and `elan/` directories as its first argument. [Unconditional midpoint theorem](RefinedOldHeight.lean) · [Physical row geometry](RefinedRowGeometry.lean) · [Global height construction](RefinedTileHeight.lean) · [Clean rebuild log](../work/phase10_six_polygon_rebuild.log)

**COMPUTED.** From the research directory run the two programs below with assertions enabled. The first uses only standard Python and verifies areas, disjointness, all polygon/carry types returning to new middles, the uniform ratio and the integer power estimate. The second uses the Z3 Python bindings and independently tests the nonlinear ratio directly on the feasible mixed branches. Across 1,134 types there are 1,068 empty types, 19 all-old, 27 with an old middle and a new endpoint, four lower one-bit returns, four upper one-bit returns, three zero-bit returns and nine all-new. The proof above applies to every real point in the open polygons. External mathematical review is pending.

    python work/phase9_refined_three_lift.py
    python work/phase9_joint_small_c.py

**COMPUTED.** Exact vertices and integer half-plane inequalities for all six polygons are available as a machine-readable file. The optional grid check selects a translation that hits the new patch nine times. All 2,705 occupied sites on that side-96 grid peel to empty. [Polygon data](../work/phase9_joint_small_c.json) · [Independent audit and run instructions](../work/phase9_joint_small_c.md)
