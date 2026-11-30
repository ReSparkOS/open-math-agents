# How many points must move to enlarge a finite-field norm graph?

**PROVED ON PAPER.** Let \(p\ge5\) be prime, \(Q(x)=\operatorname{Norm}_{\mathbb F_{p^2}/\mathbb F_p}(x)\), and \(G=\{(x,Q(x)):x\in\mathbb F_{p^2}\}\). Call a set a cap here if it contains no proper three-term arithmetic progression. Set \(k=(p+1)/2\).

* To add any one point outside \(G\) and recover a cap, the exact minimum number of old points that must be deleted is \(3k\).
* Let \(A\) be any cap with \(n=|A\setminus G|>0\) additions and \(h=|G\setminus A|\) deletions. Then
  \[
  h\ \ge\ \max\left(3k,\frac{nk^2}{k+2n-2}\right).
  \]
  In particular, if \(|A|\ge |G|=p^2\), then \(n\ge h\) and
  \[
  h\ \ge\ \max\left(\frac{3(p+1)}2,\frac{p^2+7}{8}\right).
  \]
  This excludes changes of fewer than the stated number of old points around this particular cap. It leaves open how large a different cap can be.

## One addition

Write \(g(x)=(x,Q(x))\). Anisotropy gives \(Q(u)\ne0\) when \(u\ne0\), while
\[
  Q(z-u)+Q(z+u)-2Q(z)=2Q(u).
\]
Hence \(G\) itself is a cap. Fix a new point \(a=(z,Q(z)+c)\), \(c\ne0\). Enumerate all proper progressions through \(a\) with two old points by the role of \(a\).

| Role of \(a\) | Required old pair | Equation |
|---|---|---|
| Middle | \(g(z-u),g(z+u)\) | \(Q(u)=c\) |
| Endpoint | \(g(z+u),g(z+2u)\), with \(g(z+u)\) the middle | \(Q(u)=-c/2\) |

For each nonzero field value the norm takes that value exactly \(p+1\) times. Indeed, on the cyclic group \(\mathbb F_{p^2}^{\times}\) it is \(x\mapsto x^{p+1}\), whose image has \(p-1\) elements. Identifying \(u\) with \(-u\) in the first row gives \(k\) disjoint old pairs. The second row gives \(2k\) more pairs, joining the norm circles of radii \(-c/2\) and \(-2c\) around \(z\). Multiplication by two bijects these two circles. The three radii \(c,-c/2,-2c\) are distinct because \(p\ge5\). Thus all \(3k\) pairs have disjoint endpoints. Every repair hits every pair; deleting exactly one point from each pair is sufficient, since \(G\) already contained no proper progression.

## Several additions

Each addition \(a=(z,Q(z)+c)\) forces one deletion from each of its \(k\) antipodal pairs on \(C_a=\{x:Q(x-z)=c\}\). From the old holes there select one endpoint per pair, giving a set \(E_a\) of exactly \(k\) bases. Distinct additions produce circles intersecting in at most two points. For the same center they have distinct radii and are disjoint. For distinct centers, subtracting the two circle equations leaves a nonconstant affine-linear equation, since the norm's polar form is nondegenerate. On the resulting affine line the original norm equation is quadratic with nonzero quadratic coefficient by anisotropy, so it has at most two roots.

For each deleted base \(x\), let \(r_x\) count the selected sets \(E_a\) containing it. Counting incidences and pairwise intersections gives
\[
   \sum_x r_x=nk,\qquad
   \sum_x r_x^2
   = nk+2\sum_{a<a'}|E_a\cap E_{a'}|
   \le nk+2n(n-1).
\]
Cauchy–Schwarz gives the claimed lower bound \(h\ge nk^2/(k+2n-2)\). The right side is increasing in positive \(n\) because \(k>2\). When \(n\ge h>0\), substituting \(h\) for \(n\) and canceling gives \(2h\ge k^2-k+2\). The separate single-addition lower bound holds for every \(n>0\) by retaining one chosen addition and discarding all the others.

**COMPUTED.** The independent checker constructs conflicts directly from pairs of points of \(G\), using all three possible positions of the outsider. It checks every outsider, every pair of middle circles, and explicit repairs at \(p=5,7,11,13\). It also tests a replacement of the same size obtained by adding a linear function to the norm. The proof above covers all stated primes. [Runnable checker](../work/phase31_norm_trade.py) · [Output](../work/phase31_norm_trade.log)
