# How many addition equations does it take to force a progression?

**PROVED ON PAPER.** There are three-part integer addition relations in \([0,N)\) with \(N^2\exp[-O(\sqrt{\log N})]\) or more true rows, a connected incidence graph, and minimum degree at least \(N\exp[-O(\sqrt{\log N})]\), for which every rational linear certificate of an internal proper three-term progression uses at least \(\exp(\Omega(\sqrt{\log N}))\) distinct rows. The same lower bound holds for the sum of the absolute coefficients when the target has coefficients \(1,-2,1\). In the exhibited integer realization, making the first and third parts progression-free requires deleting at least \(1/3-o(1)\) of each. Every subsystem below the certificate threshold admits a simultaneous progression-free integer relabeling in the **same** \([0,N)\), preserving the order within each part and every nonrow of the original relation.

Here the three parts are separately labeled, and *every* triple \(x+y=z\) in their Cartesian product is included. A row has incidence vector \(e_x+e_y-e_z\) in the rational vector space on the labeled sites. A certificate expresses \(e_a-2e_b+e_c\), for three different sites in one part, as a rational combination of rows. The theorem concerns using the addition equations to infer progressions. An observer who knows the integer labels can of course check any proposed progression directly.

## An explicit path in a polynomial-size interval

**PROVED ON PAPER.** Let \(p\ge3\) be prime. Define \(K=32p^3\) and
\[
 d_i=K+i+3p(i^2\bmod p)\qquad (0\le i<p).
\]
Repeat the word \(d_0,d_1,\ldots,d_{p-1}\) three times. Write \(P_0=0\) and \(P_j\) for the sum of its first \(j\) terms. The parts are
\[
 X=\{P_0,\ldots,P_{3p}\},\quad
 Y=\{0,d_0,\ldots,d_{p-1}\},\quad
 Z=\{P_1,\ldots,P_{3p}\}.
\]
All sites lie in \([0,100p^4)\), since \(0\le d_i-K<3p^2\). Write \(x_j=P_j\), \(z_j=P_j\), \(y_*=0\), \(y_i=d_i\) for the distinct labeled sites. For \(1\le j\le3p\) and \(i=(j-1)\bmod p\) the complete relation consists of
\[
           A_j=e_{x_{j-1}}+e_{y_i}-e_{z_j},\qquad
           B_j=e_{x_j}+e_{y_*}-e_{z_j}.                        \tag{1}
\]
Indeed each prefix has the form \(jK+E_j\) with \(0\le E_j<9p^3\). In an equation \(P_j+d_i=P_l\) the coefficient of \(K\) must vanish, so \(l=j+1\); the increments are distinct modulo \(3p\). The zero increment gives exactly \(P_j+0=P_j\).

There are no proper progressions in \(Y\). The zero increment cannot occur in one, since all positive increments are between \(K\) and \(2K\). For three positive increments at indices \(i,r,j\), reduction of the midpoint equation modulo \(3p\) gives the ordinary equality \(i+j=2r\). The remaining terms then give \(i^2+j^2=2r^2\bmod p\), so \(2(i-r)^2=0\bmod p\) and the three indices coincide.

In \(X\), a proper progression must occur at equally spaced ranks \(t,t+\ell,t+2\ell\), because the absolute midpoint discrepancy of the \(E_j\) is below \(18p^3<K\). Its two consecutive length-\(\ell\) increment sums must agree. Modulo \(p\) corresponding increments in the second interval exceed those in the first by \(\ell\), so \(\ell^2=0\bmod p\). Since \(1\le\ell\le3p/2\), one has \(\ell=p\). Conversely every allowed such triple is a progression by periodicity. The same argument applies in \(Z\). Taking starts \(0,\ldots,p-1\) in \(X\), or \(1,\ldots,p\) in \(Z\), gives \(p\) vertex-disjoint progressions in each part.

## Exact certificate length

**PROVED ON PAPER.** The \(6p\) rows in (1) are linearly independent. In a zero combination the coefficient of each \(z_j\) forces the coefficients on \(A_j,B_j\) to be opposites. The \(x_0\) coordinate sets the first coefficient to zero, and the remaining \(x_j\) coordinates propagate zero along the path.

For the progression of \(X\) beginning at \(t\), let \(a_j=1\) for \(t<j\le t+p\), \(a_j=-1\) for \(t+p<j\le t+2p\), and \(a_j=0\) otherwise. Then
\[
 e_{x_t}-2e_{x_{t+p}}+e_{x_{t+2p}}=\sum_j a_j(A_j-B_j).
\]
The \(y_i\) terms cancel because each of the two intervals contains the whole increment word. This unique certificate uses \(4p\) rows with unit absolute coefficients. For the progression of \(Z\) beginning at \(t\ge1\), subtract \(B_t-2B_{t+p}+B_{t+2p}\) from the displayed certificate. This adds a coefficient \(-1\) at \(B_t\), reverses the coefficient at \(B_{t+p}\), and cancels the coefficient at \(B_{t+2p}\). Its support size and absolute coefficient sum are again exactly \(4p\). An identity forced by the rows must hold for the displayed integer labels, so the preceding enumeration covers every possible internal progression target.

## Amplification by genuine progression-free integer sets

**PROVED ON PAPER.** For each large \(T\) there are three integer progression-free sets in \([0,T)\) with a connected complete addition relation \(F\), minimum degree \(m\ge T\exp[-O(\sqrt{\log T})]\), and at least \(m^2\) rows. To see this take a Behrend cap \(S\subset[0,T/10)\) of cardinality \(T\exp[-O(\sqrt{\log T})]\), put \(b=\max S\), and average \(s+s'-s''\) over its at most \(3b+1\) possible values. For some \(v\) the parts \(S+b,S+b,S+v+2b\) have at least \(E_0=|S|^3/(3b+1)\) rows. Iteratively delete vertices of current degree less than \(m=E_0/(6T)\); fewer than \(3Tm\) rows can be lost. Keep one remaining connected component. Each vertex lies on at least \(m\) edges, each with a different vertex in either other part since an addition row is determined by two entries. Thus every part has at least \(m\) sites, the component has at least \(m^2\) rows, and it is the complete addition relation on its three surviving parts. [F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*, 1946](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

Pair the coarse and fine parts in their given order and encode a pair \((x,u)\) as \(3Tx+u\). A sum equation, or an internal midpoint equation, holds exactly when both corresponding coarse and fine equations hold, since the magnitude of the fine residual is less than \(2T\). The complete product relation therefore has \(6p|F|\) rows, minimum degree at least \(m\), and labels in \([0,301p^4T)\). It is connected. Each fixed fine row supplies a connected copy of (1). Two fine rows sharing a vertex give copies intersecting in the corresponding coarse part; connectedness of \(F\) joins all the copies.

Every actual proper progression in a product part has a common fine label, because the fine parts are progression-free. Projection forgetting that label sends each product row to a single coarse row. A rational certificate for an internal progression therefore gives one of the preceding coarse certificates. Grouping like terms can only reduce support size and absolute coefficient sum. Conversely every product progression has a \(4p\)-row certificate by choosing a fine row through its common fine label and lifting its coarse certificate. In the first and third product parts the disjoint physical progressions require at least the respective fractions \(p/(3p+1)\) and \(1/3\) to be deleted to make the original integer labels progression-free.

## Short subsystems have progression-free realizations in the same interval

**PROVED ON PAPER.** Put \(D=4p(3p+1)\) and \(R=4D+1\). Scale all three original coarse parts by \(R\) before encoding the fine coordinates. This preserves every preceding row, certificate, and physical progression. For any specified collection of fewer than \(4p\) product rows mark all represented coarse row types in (1). Give each marked type residual zero. Choose the residual of each unmarked type independently and uniformly in \(\{1,\ldots,4p\}\), writing \(\alpha_j,\beta_j\) for the residuals of \(A_j,B_j\).

Realize these residuals by perturbations from the scaled coarse labels. Set \(\Delta x_0=0\), leave the middle part fixed, and recursively put
\[
             \Delta z_j=\Delta x_{j-1}-\alpha_j,\qquad
             \Delta x_j=\Delta z_j+\beta_j .
\]
Each change has absolute value at most \(D\). The new row residuals are exactly the prescribed ones. Since \(R>4D\), every original coarse nonrow remains a nonrow, the order in each part is preserved, and no new proper midpoint equality is created.

Each of the \(2p+1\) original physical progressions has a certificate with \(4p\) distinct unit coefficients. At least one coefficient belongs to an unmarked row. After fixing all other residuals, at most one of the \(4p\) choices for that residual keeps this progression. By the union bound some choice destroys every original progression. The three new coarse parts are therefore progression-free and realize **exactly** the marked coarse row types. Their labels remain nonnegative and below \(10000p^6\), since \(x_0=y_*=0\) are unchanged and all other original sites were at least \(K\). After encoding with the unchanged fine caps the product parts are progression-free, all selected product rows hold, and every original product nonrow remains absent. Unselected product rows of a marked coarse type can still hold.

Both realizations lie in \([0,N)\) with \(N=40000p^6T\). The original diameter is of order \(N\), since \(P_{3p}\ge96p^4\) and \(R\ge48p^2\). Each label moves by at most \(3TD=O(N/p^4)\). For a concrete infinite sequence take \(p\) through odd primes and \(T=\lceil\exp((\log p)^2)\rceil\). Now \(\log p=\sqrt{\log N}+O(1)\), giving the cardinality, minimum degree, and certificate length claimed at the start.

The conclusion rules out bounded or polylogarithmic positive-row certificates under the stated density and degree assumptions, even with known part orders and a common ambient interval. It leaves open methods exploiting the structure of the entire addition relation, stronger expansion, or the exact integer positions. It gives no new estimate for \(r_3(N)\).

**COMPUTED.** The standard-library checker exhausts the actual rows and internal progressions for \(p=3,5,7,11,17,23\), checks the signed vector certificate for every target, and verifies the complete product relations against a small connected three-site cap alphabet. At \(p=23\) it finds 138 rows and 47 internal progressions; all their certificates have exactly 92 unit coefficients. At each prime it also produces 15 exact, order-preserving, progression-free integer relabelings for subsystems of \(4p-1\) coarse rows, including three one-row deletions from a single certificate's support. [Exact checker](../work/phase42_rank_long_certificates.py) · [Transcript](../work/phase42_rank_long_certificates.log)
