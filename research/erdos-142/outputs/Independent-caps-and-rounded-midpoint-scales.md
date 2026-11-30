# What a high rounded-midpoint count forces at a short scale

Write \(W(A)\) for the number of unordered pairs of opposite parity in an integer set \(A\) whose lower rounded midpoint belongs to \(A\). A cap is a set with no nonconstant ordinary three-term progression. Write

$$F(X,Y)=|\{(u,v)\in X^2:2u-v\in Y\}|.$$

**PROVED ON PAPER.** Suppose \(X,Y\) are caps, \(X\subset[0,M)\), \(|X|=m\), and \(F(X,Y)=\delta m^2\) with \(\delta^2m\ge20\). There is a step

$$1\le d\le \frac{20M}{\delta^2m}$$

and a subset \(V\subset X\) of size at least \(\delta^2m/8\) on which **all four** equations \(x+z-2y=\pm2d,\pm4d\) have no solutions. On the other hand, an arbitrarily long prescribed sequence of binary scales can reveal no rounded midpoint at all in the children, even when the parent set has both near-Behrend density and many rounded midpoints. The two claims concern an adaptively chosen step and prescribed binary scales, respectively. [Original rounded-midpoint equivalence](Rounded-midpoints-and-the-original-progression-count.md)

## Exact reduction to independent caps

**PROVED ON PAPER.** For \(A=2X\cup(2Y+1)\), its two compressed parity parts \(X,Y\) are caps whenever \(A\) is a cap. A rounded pair has endpoints \(2i,2j+1\), and its middle is \(i+j\). Splitting this middle according to parity gives the exact identity

$$W(A)=F(X,Y)+F(Y,X-1).$$

Conversely, for **arbitrary independent caps** \(X,Y\), the set \(4X\cup(4Y+1)\) is a cap and has \(W=F(X,Y)\). A zero-defect row has all three tags equal by reduction modulo four. A unit-defect row has mixed endpoint tags and midpoint tag zero. Thus the respective maximum counts under the budgets \(|A|\le n\) and \(|X|+|Y|\le n\) differ by at most a factor of two.

**PROVED ON PAPER.** More generally take arbitrary integer caps \(U,V,W\), nonzero integer coefficients \(a,b,c\), and target \(t\). For any integer \(q\ge8\), place the following three caps in distinct residue classes:

$$2qaU,\qquad -qbV+qt+1,\qquad 2qcW+3.$$

Their union is a cap. The tags \(0,1,3\) contain no nonconstant ordinary midpoint row, and their largest possible absolute defect is six, less than \(q\). Taking one endpoint from the first chart, the middle from the second and the other endpoint from the third gives defect one precisely when \(au+bv+cw=t\). Each solution gives a different rounded pair. Thus a uniform bound on \(W\) gives the same saving for this entire class of three-variable equations, regardless of the coefficients or relative translations. The reverse implication is immediate by taking three copies of the same set and the unit-defect equation. The size budget for the three sets is their sum.

## The forced short step

**PROVED ON PAPER.** Join a center \(u\in X\) to \(v\in X\) if \(2u-v\in Y\). At least \(\delta m/2\) centers have degree at least \(\delta m/2\), by counting all \(\delta m^2\) edges. Put \(\ell=\lceil4/\delta\rceil\). Order these centers and split them into consecutive blocks of \(\ell\), discarding a final incomplete block. The size hypothesis guarantees at least \(2\ell\) rich centers. The complete blocks have total span at most \(M\). Some block has span at most \(4\ell M/(\delta m)\le20M/(\delta^2m)\).

The mean number of neighbors a point \(v\in X\) has in this block is at least \(\ell\delta/2\ge2\). Convexity of \(s(s-1)/2\) shows that the number of pairs of distinct centers counted with their common neighbors is at least \(m\ell^2\delta^2/16\). Dividing by the number of pairs gives two centers \(u,u+d\) with a common neighborhood \(V\) of size at least \(m\delta^2/8\).

More generally a complete bipartite subgraph on \(U,V\) satisfies \(2\cdot U-V\subset Y\), where \(2\cdot U=\{2u:u\in U\}\). Let \(D(S)=\{x+z-2y:x,y,z\in S\}\). Then

$$2\cdot D(U)\ \cap\ D(V)=\{0\}.$$

Indeed an equality of these residuals gives a midpoint row in \(2\cdot U-V\), hence all three resulting points are equal. The map \((u,v)\mapsto2u-v\) is injective on \(U\times V\). If two different pairs gave the same point, swapping their second coordinates would give two further points of \(Y\) at nonzero opposite distances from it. Thus the three original pairs coincide as well. For \(U=\{u,u+d\}\) this proves the four exclusions. Dividing a single residue fibre of \(V\) modulo \(2d\) by its step gives a cap \(S\) avoiding defects \(\pm1,\pm2\). The union \(S+\{0,1\}\) is again a cap of size \(2|S|\), by checking the five possible defects of the two tags.

The bound on \(|V|\) loses a factor of order \(\delta^2\). The argument gives no density increment after taking a residue fibre and doubling its size. Iteration at the square-root exponent remains open.

## Long runs of binary scales can have no rounded rows

**PROVED ON PAPER.** Take any cap \(X\subset[0,M)\) of size \(m\). Summing \(F(X,X+t)\) over \(-2M<t<2M\) counts all \(m^3\) triples exactly once. Some translate has at least \(m^3/(4M)\) rows. Delete its intersection with \(X\), obtaining a disjoint cap \(Y\) with

$$F(X,Y)\ge m^3/(4M)-m.$$

Indeed \(2u-v\in X\) for \(u,v\in X\) implies \(u=v\). Fix any \(k\ge3\) and set \(q=2^k\), \(A=qX\cup(qY+1)\). Then \(A\) is a cap of size between \(m\) and \(2m\), its minimum spacing is at least \(q-1\), and \(W(A)=F(X,Y)\). Its cubic defect profile is zero at **every** integer \(3\le t\le q-3\), by reduction modulo \(q\). At every depth \(1,\ldots,k-1\), each nonempty fibre modulo \(2^j\), after subtracting its residue and dividing by \(2^j\), consists entirely of even integers. Each such fibre has zero rounded midpoint pairs. The assertions concern these specific residue fibres and defects, and do not preclude increments on other dilations.

The construction has diameter \(O(qM)\). It can also be primitive. Normalize the non-singleton \(X\) by its difference gcd before choosing \(Y\). The differences inside \(qX\) then have gcd \(q\), while every cross difference is coprime to \(q\). In particular, if \(m\ge M2^{-(C+o(1))\sqrt{\log_2 M}}\), taking any \(k=o(\sqrt{\log M})\) retains this leading density coefficient in the enlarged interval. The rounded-pair proportion is at least a constant times \(m/M\) for large \(M\). Translating the whole set into a nonnegative interval affects none of these count or spacing conclusions.

**COMPUTED.** The verifier exhausts all 45,589 caps in \([0,22)\), records the maxima by size with and without adjacent elements, and verifies the parity identity on every set. It also gives a 22-site cap with minimum spacing 1,023 and 25 unordered rounded midpoint pairs. Every defect from 3 through 1,021 is absent and all nine indicated child levels have zero rounded count. A separate 32-center example checks the four-defect exclusion on a 30-site common subcap. [Exact checker](../work/phase36_round_parity.py) · [Transcript](../work/phase36_round_parity.log)
