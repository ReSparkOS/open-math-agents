# How many points must affine tests share to bound \(r_3(N)\)?

**PROVED ON PAPER.** Suppose a relaxation for \(r_3(N)\) uses the exact progression-free subsets on every integer test of at most \(m\) points. Allow arbitrary test diameters and arbitrarily many tests. Require the local probability distributions to agree on the joint laws of every collection of at most \(d\) shared sites, with \(1\le d\le m\). Put
\[
K=dm(3m)^d.
\]
There are feasible local distributions in which **every site has occupancy probability at least \(r_3(K)/(8K)\)**. These distributions also respect affine changes of integer coordinates. For \(d\ge2\) their global matrix of first and second moments is positive semidefinite, including the row indexed by the constant 1.

**PROVED ON PAPER.** In particular, if \((d+1)\log(3m)=o(\log N)\), this relaxation cannot prove any upper bound \(r_3(N)/N\le\exp(-c\sqrt{\log N})\) with fixed \(c>0\). The verified integer lower bound at scale \(K\) gives \(r_3(K)/K\ge\exp(-O(\sqrt{\log K}))\); bounded \(K\) gives a positive constant. The feasible objective \(\sum_{x=1}^N\Pr[x\text{ occupied}]\) therefore exceeds the proposed upper bound for large \(N\). The statement concerns shared marginals through order \(d\). Additional global constraints, adaptive conditioning on larger sets, and positive semidefiniteness at higher degrees are separate questions. [Integer lower bound](SevenPolygonBaseTwo.lean)

## A global random sample and its local correction

**PROVED ON PAPER.** Take \(B\subset\{0,\ldots,K-1\}\) progression-free of size \(r_3(K)\), write \(q=2K-1\), and form the disjoint circle intervals
\[
I_j=[j/q,(j+1/2)/q),\qquad j\in B.
\]
Choose independent uniform circle elements \(\alpha,\beta\). Select an integer \(x\) when \(\alpha x+\beta\) belongs to a retained interval and record its label \(j\). Call the selected set \(H\), with singleton probability \(p=|B|/(2q)\). For distinct \(x,y\) the two images are independent uniform circle elements. Indeed \(\alpha x+\beta\) is uniform independently of \(\alpha\), and \((y-x)\alpha\) is uniform. Consequently \(\Pr[x,y\text{ have the same retained label}]=p/(2q)\). The law of this process is invariant under every affine substitution \(x\mapsto ux+v\) of integers with \(u\ne0\), because \((u\alpha,v\alpha+\beta)\) is again Haar uniform on the two-dimensional torus.

If a progression is selected, its label equation holds modulo \(q\). In fact, after multiplying by \(q\), the error in the midpoint equation from the three within-interval offsets lies strictly between \(-1\) and \(1\) and is an integer. Hence it is zero. The label equation holds over the integers since \(2K-2<q\), forcing all three labels to coincide.

For a test \(T\), \(|T|\le m\), retain the points of \(H\cap T\) whose label occurs just once in \(H\cap T\). The resulting law \(\mu_T\) is supported on genuinely progression-free subsets. For every nonempty legal \(S\subset T\) of size at most \(d\), write \(p_S=\Pr[S\subset H]\), and write \(\mu_T[S]\) for the probability that the sampled subset contains \(S\). Then
\[
0\le p_S-\mu_T[S]\le\Delta,\qquad \Delta=\frac{dm\,p}{2q}.
\]
Indeed, losing \(S\) requires some site of \(S\) to have the same retained label as another site of \(T\). The estimate follows by summing the pair probability over at most \(d(m-1)\) choices.

**PROVED ON PAPER.** The next step enforces exact overlap consistency. For \(1\le s\le d\) prescribe
\[
t_s=\Delta(3m)^{d-s},\qquad b_s=t_s-\Delta.
\]
Start with the full law \(\mu_T\). Process legal \(S\subset T\) of size \(d,d-1,\ldots,1\). At each step add an atom supported on exactly \(S\) until its containment mass equals \(p_S+b_s\). This requires a nonnegative addition of mass at most \(t_s\). To verify this inductively, earlier additions to strict supersets of \(S\) contribute at most
\[
\sum_{j>s}\binom{m-s}{j-s}t_j
\le t_s\sum_{k=1}^{d-s}3^{-k}<t_s/2.
\]
If \(s<d\), then \(b_s\ge 2t_s/3\) pays this contribution. If \(s=d\), there are no prior contributions. The initial deficit is at most \(\Delta\), giving the asserted upper bound. Distinct sets of the same size do not affect one another, and subsequently added smaller sets preserve the equality.

The total added mass is at most \(\Delta(3m)^d/2\le p/4\), since \(q\ge K=dm(3m)^d\). Divide all masses by two and place the remaining probability on the empty pattern. Every legal nonempty \(S\) of size at most \(d\) now has containment probability \((p_S+b_{|S|})/2\); every illegal \(S\) has probability zero. These values depend only on \(S\). Inclusion-exclusion yields the entire common law of occupancies on each shared subset, including absent sites. The singleton probability is at least \(p/2=r_3(K)/(4q)\).

When \(d\ge2\) the singleton and off-diagonal pair probabilities are constants \(u=(p+b_1)/2\) and \(v=(p^2+b_2)/2\). We have \(b_1/p\le1/(6m)\), hence \(v\ge p^2/2\ge u^2\), and \(u\ge v\) follows from the two-site law. On every finite host the covariance matrix is \((u-v)I+(v-u^2)\mathbf1\mathbf1^\mathsf{T}\). This proves the claimed semidefinite feasibility.

## Sharper comparison for shared singletons

**PROVED ON PAPER.** For \(d=1\) the lower bound improves to \(r_3(m)/(5m-3)\). In the same circle construction choose \(K=m\) and independently rank all sites of a test. Retain the first selected site in each occupied band. Conditional on a specified site having a retained label, the number \(Z\) of other sites in its band has mean at most \((m-1)/(2q)\). The retention probability is \(p\,\mathbb E[1/(1+Z)\mid\text{retained label}]\ge p/(1+(m-1)/(2q))\) by Jensen. Independent additional thinning equalizes all singleton marginals to \(r_3(m)/(5m-3)\). In the other direction, disjoint intervals of length \(m\) alone bound the relaxed density by \(r_3(m)/m+O(m/N)\). Thus adding arbitrary single-site weights, widely separated templates, or more scales at the same cardinality can buy at most a constant factor. The unweighted arbitrary-set comparison goes back to Komlós, Sulyok and Szemerédi, with a later proof by Ruzsa. No priority claim is made for the sampling argument. [Ruzsa, §4](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf)

## A sharp nine-point test that improves on singleton averaging

**PROVED ON PAPER + COMPUTED.** Consider the pattern on \(\{0,\ldots,8\}\), with pivot 4. Conditional on selecting the pivot, at most two of \(4\pm1,4\pm2,4\pm4\) can be selected. Both signs at one scale give a progression through the pivot. The same sign at two consecutive scales likewise gives a progression. If one point at each of the three scales were taken, their signs would therefore alternate. The offsets \(\{1,-2,4\}\) and its negative each form a progression.

In a prime cyclic group of order \(P\ge11\), apply the test after a uniformly chosen invertible affine map. For a progression-free set of \(s>0\) sites, conditional on the pivot's membership each of its six neighbours has probability \((s-1)/(P-1)\) of membership. The inequality gives \(s\le1+(P-1)/3\). This finite bound illustrates how correlations beat singleton averaging and gives no improvement to asymptotic Roth bounds.

The local calculation is sharp. With equal singleton occupancies, four equiprobable valid patterns attain \(1/2\); the first eight sites can contain at most four. With equal pair moments \(v\), the pivot inequality gives \(6v\le2u\), where \(u\) denotes the singleton probability. Thus the limiting pair constraint \(v\ge u^2\) gives \(u\le1/3\). Eighteen equiprobable valid patterns attain \(u=1/3,\ v=1/9\). These are sharp statements about this specific local relaxation. [Exact pattern weights](../work/phase11_affine_nine.json)

**COMPUTED.** Run \(\texttt{python work/phase11_affine_verify.py}\). It checks every one of the 512 nine-site patterns and every singleton and pair in the two certificates. A separate finite model exhausts 368,449 affine maps modulo 607 on ten fixed integer sites and verifies all 2,940 nonempty shared marginals through order three in the 210 four-site restrictions. It uses the same descending repair, choosing the smallest common reserve needed in that finite instance. The singleton and pair probabilities there are \(7336/368449\) and \(296/368449\). The replay uses only the Python standard library. [Exact referee](../work/phase11_affine_verify.py)
