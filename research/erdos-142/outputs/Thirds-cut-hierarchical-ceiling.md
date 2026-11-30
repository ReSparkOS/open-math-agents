# A sharp bound for the zero sheet of the three-fifths construction

**PROVED ON PAPER.** Fix the three old polygons at lower level \(3/5\), divider \(11/10\), upper cut \(6/5\), and upper-left slant \(3/2+\varepsilon\). Put \(L=3/5\) and use doubled coordinates \((a,n)\), with \(b=L-a-n\). Write

    R(x) = 3/10 + max(0,x−1/10)       for 0≤x≤1/5,
    U(a) = min(2/5, L−a, 3/10+max(0,a−1/10)).

Keep both one-bit tags in the entire open region \(0<a<1/2-\kappa, \eta<n<U(a)\). The zero tag may occupy any measurable subset of that region. Suppose the tile admits a bounded physical height above the supremum of the old heights at every new site, and satisfying the usual midpoint inequality. A strict midpoint inequality for distinct endpoints also suffices if all new heights are only weakly above that supremum.

For \(0\le \kappa\le 1/20\), \(0\le \eta\le 1/20\), and \(0\le \varepsilon<1/10\), the total physical area is at most

    181/800 + (9/100) log(6/5) + (6/25) log(5/4).

The bound is the supremum under positive trims tending to zero. The lower construction uses the perspective height and has mesh-height cap \(O(m^2)\) at each fixed choice of trims. With no coordinate trim, the same total-area upper bound holds for every \(\eta\ge 0\). This comparison fixes the two full one-bit sheets, the old polygons, and the ordering of old and new heights. [Construction and area certificate](../work/phase22_beyond_half_referee.py)

## Physical returns

**PROVED ON PAPER.** Repeated endpoints force all present lifts of one base to have identical height. On the common new domain let \(J\) be this height less the supremum of the old heights. Then \(J\ge 0\), and every actual mixed return from a new endpoint \(e\), via an old partner, to a new middle \(m\) gives \(J(e)\ge 2J(m)\). A straight midpoint within the tag-10 sheet gives ordinary midpoint convexity of \(J\). On an open convex subset, bounded midpoint-convex functions are convex. In particular the usual convex combination inequality holds on every triangle compactly contained in such a subset.

Take a zero endpoint \(q=(a,n)\). Put \(s=\min(a/2,1/5)\) and \(V=R(s)\). There are mixed returns to one-bit middles approaching \((s,V)\). For a middle \((x,m)\), the old partner is

    p₁ = 1/2−x+a/2,        p₂ = 1/2−(L−x−m)+(L−a−n)/2.

Take \(x<s\) close to \(s\) and \(m<R(x)\) close to \(V\), with \(x+m<L\). Then \(p_1>1/2\), both physical coordinates are strictly between zero and one, and the old level tends to \(7/10+V-n/2\), strictly between \(3/5\) and \(11/10\). The upper inequality uses \(n>0\). If \(J(q)=0\) under weak height separation, this very first return contradicts strictness, since the old partner has first coordinate \(>1/2\) and the zero endpoint has first coordinate \(<1/2\). Hence any retained zero has \(J(q)>0\).

From a tag-10 endpoint \((x,m)\), choose a new middle of abscissa \(y\) and level just below \(m/2\). At level exactly \(m/2\) its old partner has limiting coordinates

    p₁ = 1−y+x/2,          p₂ = 1/5+y−x/2.

For \(x/2<y<(L+x)/2\), these satisfy \(1/2<p_1<1, 0<p_2<1/2\). By lowering the middle level slightly the sum falls strictly below \(6/5\) and remains above \(11/10+\varepsilon\). Thus the whole interval is reachable by actual upper-right returns, up to endpoints and the coordinate trim. The base bound \(y+m/2\le  L\) follows from \(y\le (L+x)/2, x+m\le  L\). The child level is at most \(1/5\), below the lowest shoulder height. The next step may always use tag 10 because both odd lifts are present.

Consequently after \(j\) steps from near \((s,V)\), the reachable limiting abscissae at level \(V/2^j\) include

    [s, min(1/2−κ, L−(L−s)/2^j)].

This follows by taking the union of the preceding intervals over the connected range of parent abscissae. The displayed interval only records abscissae at least \(s\). Every finite path in its relative interior, with last level strictly above \(\eta\), is approximable by actual open rows. Perturb one step at a time, taking child levels just below half and abscissae strictly inside the allowable interval. Endpoints of the displayed interval follow by approximation.

## The area ceiling

**PROVED ON PAPER.** For \(a<2/5\), the first rightmost descendant has abscissa \(y_1=(L+s)/2\ge  a\) and level \(V/2\). The line from the initial middle through this descendant has at abscissa \(a\) the value

    E(a) = V (L−a)/(L−s).

For \(2/5<a<1/2-\kappa\), the initial middle is \((1/5,2/5)\), the first rightmost descendant is \((2/5,1/5)\), and the second can approach \((1/2-\kappa,1/10)\). The line from the initial middle through this second descendant lies at least \(L-a-\kappa\) at abscissa \(a\). For \(\kappa=0\) the two descents lie on the same line \(n=L-a\).

If a zero endpoint with \(n>2\eta\) lay strictly below its displayed bound, choose \(j\) with \(n/2\le V/2^j<n\). If equality \(V/2^j=n\) occurs on the upper side, take the next step. The descendant interval at this level contains \(a\). Indeed the right endpoints before clipping increase along the ray \(y=L-(L-s)/2^j\); the strict bound on \(n\) places this endpoint to the right of \(a\). The coordinate cutoff also lies strictly to the right of \(a\). In the second case \(V/2^j<n<L-a\le 1/5\), so \(j\ge 2\). All required levels exceed \(\eta\). The initial middle, the first or second rightmost descendant described above, and a descendant near \((a,V/2^j)\) therefore enclose \(q\) strictly in their triangle. The exceptional vertical line \(a=2/5\) has zero area.

Use a common open convex subdomain for the three actual vertices. For \(\sigma<s\) very close to \(s\), take

    x>σ,   x<1/2−κ,   η<m<R(σ),   x+m<L.

This lies in the two full sheets because \(R(\sigma)\le 2/5\) and the shoulder bound increases as \(x\) increases. Choose the first actual middle with abscissa in \((\sigma,s)\) and level slightly below \(R(\sigma)\), then perturb the finite paths. Strict enclosure persists for sufficiently small perturbations; these choices require no value or limit of the height on a boundary. All vertices have \(J\le  J(q)/2\) by the mixed rows. Convexity contradicts \(J(q)>0\).

At zero trim the zero sheet must consequently lie above \(E(a)\) for \(0<a<2/5\), and has zero area for larger abscissae. The construction fills exactly these sections in the limit. At positive trims the possible excess zero area from \(\eta<n\le 2\eta\) is at most \(\eta/8\) in physical units. Above \(2\eta\) the possible excess for \(a>2/5\) is at most \(\kappa/40\). Relative to the limiting full odd sheets, the low trim costs \(\eta/4\) and removing \(1/2-\kappa<a<1/2\) above the low trim costs at least \(\kappa(1/10-\eta)/2\ge \kappa/40\). The new-sheet Jacobian is \(1/4\). These two losses cover the excess. For \(\kappa=0\) the same argument works when \(1/20<\eta<1/10\). For \(\eta\ge 1/10\), the odd sheets already lose at least \(1/40\), and all remaining possible zero sites have total area at most \(7/200-1/80<1/40\).

**COMPUTED.** The [rational row verifier](../work/phase22_thirds_ceiling.py) checks the limiting partner formulas, the admissible old-coordinate inequalities, the two reachability rays, and the finite-trim charges.
