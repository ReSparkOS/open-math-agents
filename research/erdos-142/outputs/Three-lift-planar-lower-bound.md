# A three-lift planar construction for progression-free sets

**PROVED ON PAPER + COMPUTED.** There is an explicit open set \(S\subset[0,1)^2\) of area

\[
\theta=\frac{10500314627527}{36000000000000}
=\frac7{24}+\frac{314627527}{36000000000000}
\]

with a bounded measurable height \(H\) such that on every coordinatewise modular midpoint \(x+z\equiv2y\pmod1\) in \(S\),

\[
H(x)+H(z)-2H(y)\ \ge\ \|x-z\|_2^2.
\]

The norm uses ordinary representatives in the unit square. Consequently the largest three-term-progression-free subset of \(\{1,\ldots,N\}\) satisfies

\[
r_3(N)\ \ge\ N\,2^{-(2\sqrt{\log_2(1/\theta)}+o(1))\sqrt{\log_2 N}} .
\]

**COMPUTED.** The coefficient is \(2.66650659075698\ldots\), compared with \(2.66653901427566\ldots\) from \(7/24\). For that comparison, the strict rational area inequality suffices. This is an improvement to the lower-bound coefficient in the Elsholtz–Hunter–Proske–Sauermann construction. A matching upper bound and the asymptotic formula requested in Erdős 142 remain open. [EHPS, Proposition 2.2 and §3](https://arxiv.org/html/2406.12290v1#S3) · [Problem statement](https://www.erdosproblems.com/latex/142)

## The six open polygons

**PROVED ON PAPER.** Set \(\epsilon=10^{-6}\), \(c=169/120\), \(B=2c-1=109/60\), \(N_0=1/60\), \(\eta=1/60000\), \(L=2-B=11/60\), and \(C=1/2\). For a point \(p=(x,y)\in(0,1)^2\) write \(s=x+y\). Define \(P\) by taking the union of these three open polygons and imposing \(s<c\) throughout.

| Polygon | Additional conditions |
| --- | --- |
| Lower | \(x>1/2,\quad 2/3<s<7/6\) |
| Upper right | \(x>1/2,\ y<1/2,\quad s>7/6+\epsilon\) |
| Upper left | \(x<1/2,\ y>1/2,\quad s>7/6+\epsilon,\quad 2x+y>3/2+\epsilon\) |

This is a subset of the published EHPS tile, since \(c<17/12\). On \(P\) use their height \(H_P=24\epsilon^{-2}s^2+6(x\bmod(1/2))^2\). Their proof supplies the ordinary squared-distance inequality and \(0\le H_P\le M=100\epsilon^{-2}\). [Definition 4.1 and the proof of Proposition 2.2](https://arxiv.org/html/2406.12290v1#S4)

For \(v\in(0,1)^2\) let \(a=1-v_x\), \(n=v_x+v_y-B\), and let \(V\) consist of the points with \(\eta<n<N_0\). Thus \(0<a<L\), and both coordinates of \(v\) lie in \((1-L,1)\). Add to \(P\) the following three polygons \(Q\), writing every new point as \(q=(v+i)/2\).

| Lift \(i\) | Points used |
| --- | --- |
| \((1,0)\) | All \(v\in V\) |
| \((0,1)\) | All \(v\in V\) |
| \((0,0)\) | \(v\in V,\quad 1/12<a<1/8,\quad n>1/64\) |

The first two lifts replace almost the entire cap removed at level \(c\). The third occupies a part of the square with both coordinates below \(1/2\), outside the old tile. We use \(S=P\cup Q\).

**COMPUTED.** The six areas in the order above are \(7/36,\ 308123000003/6000000000000,\ 1598741000009/36000000000000,\ 2330889/3200000000,\ 2330889/3200000000,\ 1/92160\). Their interiors are disjoint. Their sum is \(\theta\). The exact checker recovers each polygon from its half-planes and takes its rational area. An independent checker integrates the slice lengths. [Rational polygon certificate](../work/phase9_three_lift_certificate.py) · [Independent elimination and integration](../work/phase9_widen_cut_referee.py)

## Why mixed rows can be retained

**PROVED ON PAPER.** Two old endpoints cannot have a new middle, because \( (P+P)\cap V=\varnothing\) in the torus. Indeed, if an ordinary sum giving \(v\) involves a coordinate wrap, the sum of the two old levels is at least \(v_x+v_y+1> B+1=2c\), impossible. With no wrap there must be an upper-left point, since two right points have first coordinates adding to more than one. Two upper-left points have second coordinates adding to more than one. A left point and any other old point have total level greater than \(7/6+2/3=11/6=B+N_0\), again impossible. In particular \(P\cap Q\) is empty.

Consider a mixed row \(p+q\equiv 2r\), with old endpoint \(p\), new endpoint \(q\) and new middle \(r\). Use subscripts on \(n,a,v\) for the corresponding base points.

- For either lift of \(q\) with one nonzero bit, its ordinary level is \(c+n_q/2\). Hence \(s_p\equiv c+n_r-n_q/2\pmod1\). The indicated expression lies in \((c-N_0/2,c+N_0)\). Subtracting one puts it below \(2/3\), and adding one puts it above \(c\). All old levels are in \((2/3,c)\), so \(n_q>2n_r\).
- For lift \((0,0)\), the old point has ordinary coordinates \(p=v_r-v_q/2\), since both coordinates of this difference lie strictly between zero and one. Its level is at most \(B/2+N_0<7/6\), so \(p\) lies in the lower polygon. Its first coordinate \(1/2-a_r+a_q/2\) must exceed \(1/2\). Hence \(a_q>2a_r\). The definition of this lift also gives \(n_q>1/64\).

The two cases control different coordinates. To give both a common height, set \(f=n/(C-a)\) and

\[
J(v)=(C-a) f^{48}=\frac{n^{48}}{(C-a)^{47}}.
\]

For a one-bit endpoint, \(f_q/f_r>2(C-L)/C=19/15\). For a zero-bit endpoint,

\[
\frac{f_q}{f_r}>
\frac{1/64}{N_0}\,\frac{C-a_q/2}{C-a_q}
\ \ge\ \frac{15}{16}\frac{C-1/24}{C-1/12}=\frac{33}{32}.
\]

The fraction in \(a_q\) increases on this interval. In both cases

\[
J(v_q)/J(v_r)>\frac{C-L}{C}(33/32)^{48}
=\frac{19}{30}(33/32)^{48}>5/2.
\]

For rows entirely in \(Q\), the vector \(v_x+v_z-2v_y\) is integral and each coordinate has absolute value less than \(2L<1\), so it vanishes. The carry equation now forces the endpoints to have the same lift bits. Thus \(\|x-z\|^2=\|v_x-v_z\|^2/4\). Also \(J(v_x)+J(v_z)\ge2J(v_y)\). In detail, set \(t_j=C-a_j>0\). For an ordinary midpoint \(v_y\), \(f_y\) is the weighted average of \(f_x,f_z\) with weights \(t_x,t_z\). Jensen's inequality for \(u^{48}\) on nonnegative reals, multiplied by \(t_x+t_z\), gives the assertion.

## A bounded height on the union

**PROVED ON PAPER.** Put \(J_*=\eta^{48}/C^{47}\), \(A=2M+3\), \(D=2(A+5)/J_*\). Use \(H=H_P\) on \(P\), and on \(q\in Q\) set

\[
H(q)=A+D J(v_q)+\tfrac12\|v_q\|^2 .
\]

All constants are fixed and finite. On \(Q\), \(J_*\le J\le N_0^{48}/(C-L)^{47}\). The function is measurable and nonnegative. Write the gain as the sum of endpoint heights minus twice the middle height.

1. If all three points are old, the EHPS inequality applies.
2. If the middle is old and either endpoint is new, the gain is at least \(A-2M=3\), larger than the squared chord in the unit square.
3. Two old endpoints cannot have a new middle, by the sumset argument.
4. With mixed endpoints and a new middle, \(D(J(v_q)-2J(v_r))>(D/2)J_*=A+5\). The net constant offset is \(-A\), and the quadratic contribution from the new points is at least \(-2\). The gain exceeds three.
5. With all points new, the rank term has nonnegative gain by Jensen. The term \(\|v\|^2/2\) has gain exactly \(\|v_x-v_z\|^2/4=\|x-z\|^2\).

This covers coincident endpoints and all half-period identifications. On a translated square grid of side \(q\), distinct endpoints differ by at least \(1/q\) in ordinary distance. The integer height \(\lfloor 2q^2H\rfloor\) preserves a positive gap for distinct endpoints, since flooring reduces the gain by strictly less than two. For coincident endpoints use monotonicity of the floor. The cap is \(O(q^2)\), exponent one in the group order \(q^2\). The six polygon boundaries have zero area, giving grid density \(\theta+o(1)\) as \(q\to\infty\).

## Transfer to the integers

**PROVED ON PAPER.** Let \(k\ge1\), \(d=2k\), \(K=\sup H\), and take \(r=\tfrac12(2N)^{-1/d}\). In the \(d\)-torus, a uniform slope \(b\) has each multiple \(tb\) uniform for \(1\le t\le N\). The cube of coordinate distances at most \(r\) from zero has measure \((2r)^d=1/(2N)\). By the union bound there exists a slope with none of these multiples in the cube.

On \(S^k\) the sum of the \(k\) heights is between zero and \(kK\). Partition its range into half-open intervals of width \(r^2/2\). One slice has measure at least \(\theta^k/(1+2kK/r^2)\). Every modular midpoint row in the slice has total height gain strictly smaller than \(r^2\), so every coordinate of the ordinary endpoint difference has absolute value smaller than \(r\). By averaging the translate \(t_0\), some set \(\{j\in[1,N]:t_0+jb\text{ belongs to the slice}\}\) has at least \(N\) times the slice measure. A nonconstant three-term integer progression in it would put a nonzero endpoint-index difference times \(b\) in the forbidden cube. This proves

\[
r_3(N)\ \gg_K\ (N/k)\,\theta^k N^{-1/k}.
\]

With \(k=\lceil\sqrt{\log_2 N/\log_2(1/\theta)}\rceil\), the logarithmic loss divided by \(\sqrt{\log_2 N}\) tends to \(2\sqrt{\log_2(1/\theta)}\). The possibly large fixed \(K\) affects only the multiplicative constant. This argument follows the EHPS product and random affine map with the new fixed planar input. [EHPS integer transfer](https://arxiv.org/html/2406.12290v1#S3)

## Reproduction and scope

**LEAN-CHECKED.** Lean 4.33.1 verified the carry and rank inequalities for mixed returns, a positive lower bound for the rank, and midpoint convexity of the displayed perspective function. The four-lift squared-distance identity has its own earlier Lean proof. The complete planar theorem and the final integer transfer are paper proofs. [Mixed-return lemmas](PerspectiveRank.lean) · [Perspective convexity](PerspectiveMidpoint.lean) · [Lift identity](NarrowLayerGluing.lean)

**COMPUTED.** From the research directory run the following with Python 3 and assertions enabled. The first two require only the standard library. The third uses the Z3 Python bindings and formulates modular midpoint rows independently in four endpoint coordinates.

    python work/phase9_three_lift_certificate.py
    python work/phase9_widen_cut_referee.py
    python work/phase9_joint_candidate_audit.py --old-certificate work/phase9_joint_candidate_old_height.json

The first checker enumerates modular carries and intersects open convex sum polygons. The second uses rational Fourier–Motzkin elimination. The third checks all 1,134 combinations of unordered endpoint polygons, middle polygon and carry. The supplied old-height certificate also verifies directly the 162 branches for the old quadratic height. A nonempty intersection of open polygons is open, so testing positive area also covers rows that happen to have coincident endpoints. These finite certificates concern rational polygons and types of continuum rows. The height and the integer transfer are proved above. External peer review and any claim of priority are separate from these checks. [Independent 1,134-branch audit](../work/phase9_joint_candidate_audit.py)
