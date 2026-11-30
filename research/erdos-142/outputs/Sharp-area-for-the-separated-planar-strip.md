# Sharp area for two full lifts and one optional lift

**PROVED ON PAPER.** Start with the three old Elsholtz–Hunter–Proske–Sauermann polygons cut at ordinary coordinate sum \(c\), with their positive gap \(\epsilon\), where \(7/6\le c\le17/12\). Over a full doubled strip \(0<\eta<n<h\) install both one-bit lifts and choose any measurable subset for the \(00\) lift. Here \(a=1-v_x,b=1-v_y,\ L=3-2c,\ n=L-a-b\), with \(v\) in the open unit square. Suppose the tile has a bounded squared-chord height and every new point has height at least the supremum of the old heights. The supremum of the possible areas is
\[
\Theta_*=\frac{77}{288}+\frac5{96}\ln(5/3).
\]
The statement allows varying cut, both strip edges, old gap and height. It keeps the two one-bit sheets complete and allows only the listed three lifts. More general old polygons, incomplete sheets and heights interleaved with the old ones remain open. [Exact construction and limiting transfer](Critical-cut-optimum-for-the-two-score-family.md) · [Old polygons](Refined-three-lift-lower-bound.md)

**PROVED ON PAPER.** The attaining sequence uses \(c=31/24,\ h=1/4\), a single perspective score, and fixed positive trims and finite exponents for each desired error. Each such tile gives grid height cap \(O(m^2)\) on side \(m\). Taking the accuracy of the tile first gives the limiting leading coefficient \(2\sqrt{\log_2(1/\Theta_*)}\) for the integer lower bound. No uniform cap constant across the sequence is needed. This is a paper proof. The seven- and eight-polygon Lean theorems use different tiles.

## Why every separated height obeys the rank upper bound

**PROVED ON PAPER.** Two included lifts of one doubled point have equal heights: either is a modular middle of the other repeated twice. Write \(J(v)\) for this common height minus the supremum of the old heights. It is nonnegative. Along either complete one-bit sheet, the modular row at the ordinary midpoint of any two bases shows that \(J\) is midpoint-convex. Boundedness on the open convex strip makes it convex. On an actual mixed return from a new endpoint \(q\) to a new middle \(r\), with old endpoint \(p\), one has \(J(q)\ge2J(r)+\|p-q\|^2\). In particular any new endpoint with such a return has positive rank, since its physical coordinates differ from those of its old partner. Thus the convex exclusions apply even when the infimum of the new heights equals the supremum of the old heights. No explicit formula for the height enters the upper bound.

**PROVED ON PAPER.** Write \(h_0=L-1/6\). If the old upper polygons are empty the entire tile is bounded by \(83/288<7/24\). Otherwise the gap covers the complete untrimmed upper-left section on \(7/6<s<7/6+\epsilon<c\). Its area is at least \(\epsilon/8\). Two old points have an actual midpoint over every diagonal doubled sum \(s\in(11/6+\epsilon,2)\), ruling out a full high strip there. Cutting the top down to \(h_0\) therefore costs at most \(\epsilon/8\) in physical area, even with all three lifts. Charge this against the missing old area. If no strip remains, the bound follows at once. The proof below keeps the actual old gap when generating returns, and uses the area credit only at the end. The four-row obstruction from opposite one-bit pairs also gives \(L-\eta\le1/2\). [Cap, strip and gap proofs](Cut-family-horizontal-upper-bound.md)

## The area inequality

**PROVED ON PAPER.** Work now at \(\eta<h\le h_0\). Put \(d=L-h,\ \ell=\max(0,(h-(2/3-L))/2),\ K=L-\ell\). Define four times the limiting optional area by
\[
F(K,d)=\int_0^{\min(K,2d)}
 \left[(d-a/2)\frac{K-a}{K-a/2}-(d-a)_+\right]\,da .
\]
For \(\eta<\ell\), the proof by actual mixed returns bounds the physical \(00\) area by \(F(K,d)/4\). A zero point forces a one-bit middle near \((\min(a/2,d),h)\), which forces further middles near \((K,\ell)\) and below the zero point. Their convex hull excludes every point below the joining chord. For \(\eta\ge\ell\) the corner may be missing. Iterated upper-old returns at heights \(h/2^j>\eta\) give instead the unshifted envelope of area \(F(L,d)/4\) above \(2\eta\). Between \(\eta\) and \(2\eta\) the possible excess area is at most \(M/4\), where \(M=L\eta-\eta^2/2\). The envelope difference is at most \(\ell L(2\ln 2-1)/4\). For the explicit descendants, the interior approximations and this integral see the [convex return proof](Sharp-convex-rank-ceiling-for-zero-tags.md).

For \(L>1/2\) the same upper argument remains valid. At every actual strip point \(a,b<L-\eta\le1/2\), so the near-corner constructions never need a base coordinate outside its required half-interval. At \(U=(\min(a/2,d),h)\) the old sum approaches \(c-1/2+h-n/2\), strictly between \(2/3\) and \(7/6\), since \(c\ge7/6,\ n>0,\ h\le17/6-2c\). When the lower-old corner is used, \(\ell>\eta\) guarantees \(K=L-\ell<1/2\). In the dyadic argument every intermediate level exceeds \(\eta\), giving the same coordinate margin. The old upper-right points have levels just below \(c\), which remains strictly above \(7/6+\epsilon\).

Let \(P_0(c)\) be the untrimmed old area. Before accounting for a possible excess at small cuts, the bound in doubled area units is
\[
4P_0(c)+L^2-d^2+F(K,d).
\]
Two full one-bit sheets lose \(2M\) units from the lower trim. If \(\eta<\ell\), all \(2M\) units remain available. Otherwise at least \(M-\ell L(2\ln2-1)\) units remain after charging the uncertain strip and envelope difference. This is nonnegative since \(2\ln2-1<2/5\) and \(\eta\le L\).

When \(L>1/2\), put \(u=L-1/2\). The mandatory trim gives \(u\le\eta\). Moreover \(L\le2/3\) implies \(u\le L/4,\ \eta<h\le3L/4\). In the first case \(2M\ge L\eta\ge u^2\). In the second the remaining credit is at least \(3L\eta/5-\eta^2/2\). By concavity its minimum over \([u,3L/4]\) is attained at an endpoint. The endpoint values are at least \(u^2\), using \(u\le L/4\) (the second value is \(27L^2/160\)). Thus at least \(u^2\) units of area credit remain at all these cuts.

At fixed \(L\) the displayed bound increases with \(h\): the derivative of \(F\) is at least \(-d\), while that of \(L^2-d^2\) is \(2d\). The proof differentiates the section widths on their intervals, where the integrand vanishes at its moving right edge. At \(h=h_0\) we have \(d=1/6,\ K=\min(L,5/12)\). Then \(F\) increases with \(K\). For \(L\le1/2\) old area plus both ideal sheets is \(7/24\). For \(L>1/2\) it is \(7/24+u^2/4\): in the range \(c<s<5/4\) the old width is \(1/2\), while the full sheets restore \(3-2s\); their integrated excess is \((5/4-c)^2\). The credit just proved pays the entire excess. Consequently every permitted tile has area at most \(7/24+F(5/12,1/6)/4=\Theta_*\). The earlier gap charge remains valid because none of the envelope estimates reinstated any old point above its actual allowed level. [Width derivatives and evaluation of the integral](Critical-cut-optimum-for-the-two-score-family.md)

**COMPUTED.** The exact rational referees enclose the coefficient between \(2.65802617484457580137\) and \(2.65802617484457580142\). A single positively trimmed witness has area at least \(3527591839600000309/12000000000000000000\). An independent check enumerates modular mixed returns, old pairs with a new middle and all-new endpoint pairs on doubled grids of sides 24, 48, 72 and 96. On the largest grid it checks 122894 one-bit and 10948 zero-tag mixed returns. These are independent finite tests of the row classification. The continuum inequality comes from the preceding proof. [Finite area certificate](../work/phase15_family_certificate.py) · [Modular-row referee](../work/phase15_critical_modular_referee.py) · [Second limit calculation](../work/phase14_convex_return_ceiling.py)

