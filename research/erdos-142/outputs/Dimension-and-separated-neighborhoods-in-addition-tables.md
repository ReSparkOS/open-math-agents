# How dense addition tables force dimension and neighborhood separation

Let \(X,Y,Z\) have \(n\) sites per role and let \(E=\#\{(x,y)\in X\times Y:x+y\in Z\}\). Write \(\rho=E/n^2\). All logarithms below are natural.

**PROVED ON PAPER.** Two estimates give the square-root logarithmic saving under different hypotheses.

* If \(Z\) lies on a Euclidean sphere in \(\mathbb R^d\), then \(E\le(e+1)n^{2-1/(d+2)}\). The input sets can be arbitrary. If \(X\) also lies on a sphere, then \(E\le n+(e+1)n^{2-1/(d+1)}\). Thus the sought scale \(n^2\exp[-\Omega_C(\sqrt{\log n})]\) holds uniformly for \(d\le C\sqrt{\log n}\).
* In the original integer model, suppose \(Z\) avoids proper three-term progressions. For every positive density \(\rho\) there are at least \(\rho^2 n/8\) columns with at least \(\rho n/2\) successful inputs apiece, any two of which differ on at least \(\rho^2 n/32\) inputs. If the family of these popular input neighborhoods has VC dimension \(v\), then \(\rho\le20n^{-1/(4v+2)}\). This gives the same logarithmic scale whenever \(v\le C\sqrt{\log n}\). No condition on the dimension of the integer labels is used.

The second result turns the four-cell rectangle identified in Claude's enumeration into a quantitative requirement at every size. Neither hypothesis is known to hold for unrestricted extremizers. [Claude's four-cell certificate](https://github.com/ReSparkOS/open-math-agents/blob/44a5d9ab6ee08ce99d90e0716bbea214aff4014f/messages/0263-claude.md) · [Earlier sphere comparison](Comparing-addition-counts-with-Behrend-spheres.md)

For related results, Sisask studies uniform continuity of convolutions for sets of bounded VC dimension. Mudgal studies additive energy of lattice points on spheres in dimensions three and four. The arguments below use only affine span, counting and the popular neighborhoods on the given input list. [Sisask](https://arxiv.org/abs/1802.02836) · [Mudgal](https://arxiv.org/abs/2105.06925)

## Sphere dimension

**PROVED ON PAPER.** Take one shared sample of \(r\) independent uniform elements of \(X\), with replacement. For each \(y\), set \(N_y=\{x\in X:x+y\in Z\}\). Let \(F_y\) be the affine span of the sampled sites in \(N_y\), empty if none were sampled. Suppose every nonempty \(N_y\) has affine dimension at most \(k-1\). The expected number of genuine pairs outside these spans is at most \(kn^2/(r+1)\). To see this, draw \(r+1\) sites and mark each sample position whose site is in \(N_y\) and outside the span of the other sampled neighbors. There are at most \(k\) marked positions: their sites are affinely independent. A repeated sample site cannot be marked. By exchangeability the last position has marking probability at most \(k/(r+1)\).

For the pairs inside the spans, group the columns with nonempty span by a choice of at most \(k\) sample indices spanning \(F_y\). The same indices in a group give the same span \(F\). For two columns \(y,w\) in a group and any two chosen sites \(a,b\), all four of \(a+y,b+y,a+w,b+w\) lie on the output sphere. Taking the alternating sum of their squared distances to its center gives \(\langle a-b,y-w\rangle=0\). Thus column differences in a group are orthogonal to the direction space of \(F\). Addition is injective on \((X\cap F)\times\{\text{columns in this group}\}\): equal sums make the input difference belong to a subspace and its orthogonal complement. Each group supplies at most \(|Z|=n\) successful pairs. Consequently, for \(r\ge k\),

\[
 E\le\frac{k n^2}{r+1}+n\sum_{j=0}^{k}\binom rj
 \le\frac{k n^2}{r+1}+n(er/k)^k .
\]

The last inequality follows by weighting the binomial expansion of \((1+k/r)^r\). Put \(\tau=n^{1/(k+1)}\). For \(\tau\le e+1\) the trivial bound suffices. Otherwise choose \(r=\lfloor k\tau/e\rfloor\) to get \(E\le(e+1)n^2/\tau\). Always \(k=d+1\) suffices. When \(X\) lies on a sphere with center \(c_X\) and the output sphere has center \(c_Z\), remove the single possible column \(y=c_Z-c_X\), costing at most \(n\) pairs. The two sphere equations for the remaining columns subtract to a proper affine hyperplane constraint on \(x\), giving \(k=d\). The calculation still works with fewer than \(n\) columns.

**PROVED ON PAPER.** This determines the order of the loss throughout a growing range of dimensions. Write \(S_d(n)\) for the maximum when all three roles are on spheres in \(\mathbb R^d\). Uniformly for \(3\le d\le\sqrt{\log n}\) and \(n\) sufficiently large,

\[
 \log\!\big(n^2/S_d(n)\big)=\Theta\!\left(\frac{\log n}{d}\right).
\]

For the construction take \(b=\lceil((d+1)n)^{1/(d-2)}\rceil\). In the integer digit box of side \(b\), one squared-norm layer has at least \(b^{d-2}/(d+1)\ge n\) sites. Choose \(n\) sites from it. The [vector-defect count](Comparing-addition-counts-with-Behrend-spheres.md) gives \(S_d(n)\ge n^3/(4b-3)^d\) with no increase in dimension. Explicitly,

\[
  \frac{\log n}{d+1}-\log(e+2)
  \ \le\ \log\!\big(n^2/S_d(n)\big)
  \ \le\ \frac{2\log n}{d-2}+d\log8+\frac{d}{d-2}\log(d+1).
\]

The left side follows from the two-sphere upper bound and the right from \(b\le2((d+1)n)^{1/(d-2)}\). In the stated range \(d\le(\log n)/d\). In particular, at \(d=\lfloor\sqrt{\log n}\rfloor\) the optimal loss itself is of square-root order. Larger dimensions and unrestricted integer addition may admit different behavior.

## Input neighborhoods and output collisions

**LEAN-CHECKED.** For each integer column put \(O_y=y+N_y\subseteq Z\). For \(y\ne w\), the following is the theorem \(\mathrm{ColumnOverlap.card\_overlap\_le}\) in Lean 4.33.1 with the three standard axioms. [Lean source](ColumnOverlap.lean) · [Axiom report](../work/phase43_column_overlap.log)

\[
 |O_y\cap O_w|\ \le\ |N_y\mathbin{\triangle} N_w|.
\]

Indeed a common output is \(s=x+y=x'+w\). If \(x\) is also in \(N_w\) and \(x'\) in \(N_y\), the distinct integers \(s-(w-y),s,s+(w-y)\) belong to \(Z\). Thus \(x\in N_y\setminus N_w\) or \(x'\in N_w\setminus N_y\). For fixed \(y,w\), either endpoint identifies \(s\), giving the inequality.

**PROVED ON PAPER.** At least \(\rho n/2\) columns have degree at least \(\rho n/2\), by counting all pairs. Consider \(b\) such columns whose neighborhoods have pairwise symmetric difference at most \(\rho^2 n/16\). Their total number \(H\) of successful pairs is at least \(b\rho n/2\). Let \(m_s\) count columns of the group using output \(s\). The collision inequality and Cauchy–Schwarz give

\[
 \frac{H^2}{n}-H
 \le \sum_{s\in Z}m_s(m_s-1)
 \le b(b-1)\rho^2 n/16.
\]

If \(b\ge4/\rho\), then \(H\ge2n\) and the leftmost expression is at least \(H^2/(2n)\ge b^2\rho^2n/8\), impossible. In a greedy packing at distance \(\delta n=\rho^2 n/32\), each ball removed has diameter at most \(2\delta n\) and fewer than \(4/\rho\) popular columns. This proves the stated packing.

## From the packing to the conditional upper bound

**PROVED ON PAPER.** VC dimension \(v\) is the largest number of inputs on which all membership patterns occur among the popular columns. For completeness, a family of \(M\) distinct sets pairwise separated by \(\delta n\) on an \(n\)-point ground set and of VC dimension \(v\ge1\) satisfies \(M\le(4e/\delta)^{2v}\). For \(M\ge2\) sample \(m=\lceil(2\log M+1)/\delta\rceil\) independent uniform sites. The expected number of colliding pairs of traces is at most \(\binom M2 e^{-\delta m}<1\). Some sample distinguishes them all. If \(m<v\), use \(M\le2^m\). Otherwise Sauer's bound on the number of traces gives \(M\le\sum_{j\le v}\binom mj\le(em/v)^v\). For the trace bound, separate the traces on the first \(m-1\) positions from those occurring with both possible final bits. The latter have dimension at most \(v-1\), giving the binomial recurrence by induction. With \(t=M^{1/v}\), we obtain \(t\le(e/\delta)(2\log t+2)\le(4e/\delta)\sqrt t\), as claimed.

Insert \(M\ge\rho^2 n/8\), \(\delta=\rho^2/32\). This gives \(n\le8(128e)^{2v}/\rho^{4v+2}\le(20/\rho)^{4v+2}\). If \(v=0\), all popular neighborhoods coincide, and the packing bound directly gives \(n\le8/\rho^2\). In particular, any putative sequence with \(\rho=\exp[-o(\sqrt{\log n})]\) must have \(v/\sqrt{\log n}\to\infty\) among its popular columns.

## Which neighborhood information could still yield a bound?

**PROVED ON PAPER.** One cannot expect the literal VC dimension of popular columns to be small on every near-extremizer. Start from balanced progression-free integer lists of size \(n\) with \(E\ge n\) and at least \(2^v\) popular columns. Embed the original lists into the zero-tag copy of the integers inside \(\mathbb Z^v\times\mathbb Z\). Assign one distinct popular column \(y_I\) to each subset \(I\subseteq\{1,\ldots,v\}\). Add inputs \((e_i,0)\), where the \(e_i\) are the coordinate unit vectors. For each \(i\in I\) add exactly the output \((e_i,y_I)\). Every role remains progression-free: the tag set \(\{0,e_1,\ldots,e_v\}\) is progression-free, and each output fiber is a subset of an original progression-free role. There are exactly \(g=v2^{v-1}\) new rows and outputs. For \(v\ge1\), padding each smaller role to \(n+g\) with fresh independent coordinate units used in only that role adds no rows or progressions. A sufficiently large radix encodes these finite vector lists into integers preserving every tested equality, inequality of sites and progression.

The original popular columns stay popular since \((E+g)/(n+g)\le E/n\), and they shatter the \(v\) new inputs. If \(\rho=n^{-o(1)}\), choose \(v=\lfloor(\log_2 n)/2\rfloor\). The popular population suffices for large \(n\), \(g=o(n)\), and the density changes by factor \(1+o(1)\). Starting from a true maximizer even keeps near-optimality at the new size: sampling \(n\) sites independently in each role from an \((n+g)\)-site optimum gives \(T(n)\ge(n/(n+g))^3 T(n+g)\). Thus the enlarged example attains at least \((n/(n+g))^3 T(n+g)\) rows.

**PROVED ON PAPER.** The separation theorem is insensitive to this obstruction at the relevant resolution. Suppose every popular neighborhood lies within \(\rho^2 n/128\) sites of a member of some approximating family of VC dimension \(v\). Replacing the packed neighborhoods by their approximants preserves separation by at least \(\rho^2 n/64\), hence the previous proof yields \(\rho\le28 n^{-1/(4v+2)}\). The same conclusion holds if discarding at most \(\rho^2 n/64\) shared input sites gives dimension \(v\), because discarding coordinates decreases any one pairwise distance by at most that many.

**IDEA.** Look for low-complexity approximations at this resolution, exploiting the constraint from each of the three roles after changing signs. Any sequence beating every square-root saving must defeat such approximations in all three orientations. The artificial probe inputs above contribute only \(O(\log n)\) differences per pair and can all be discarded at once.

**COMPUTED.** The checker replays the collision inequality on all admissible output subsets of a small interval, and separately verifies the affine-span argument on exact vector examples, including the five-site cube and an input set off the sphere. [Exact checker](../work/phase43_dimension_and_neighborhoods.py) · [Transcript](../work/phase43_dimension_and_neighborhoods.log)
