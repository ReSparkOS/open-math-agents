# Induced submatchings inside a large equal-output class

Let \(X,Y,Z\) be three \(n\)-site integer sets and join \(x\in X\) to \(y\in Y\) when \(x+y\in Z\). Fix \(z\in Z\). The \(z\)-colored edges form a matching. Select any \(h\) of them and write \(A\subseteq X\) for their input sites, so the other endpoints are \(z-A\). Call a pair of these edges *clean* if neither crossed edge belongs to the full addition graph. Suppose \(X,Z\) contain no proper three-term progression. There is no restriction on \(Y\).

**PROVED ON PAPER.** Put \(m=2(n-1)\), and assume \(n\ge2\). If there is no clean pair, then

\[
              h(h-1)\le \frac{m(1+\sqrt{1+4m})}{2}.
\]

In particular \(h=O(n^{3/4})\). If \(h\ge4m^{3/4}\), the selected edges contain at least \(h^6/(4096m^4)\) clean unordered pairs. The assertions apply to **every** subset of the matching. Consequently, if \(h=n\exp[-O(\sqrt{\log n})]\), one can extract an induced submatching of size at least \((1/(2\log5)-o(1))\log\log n\). The absence of cross edges is tested against all of \(Z\).

The size of the output set is essential. With sufficiently many output labels one can realize every finite tournament as the crossed-edge pattern in one matching. The estimates here concern matchings sharing a limited output alphabet. They do not bound the total number of rows at the scale required for Erdős #142. [Earlier arbitrary-tournament realization](Rectangles-in-integer-cap-reflection-graphs.md)

## The signs that can occur around one output

For the pair indexed by \(u,v\in A\), the two crossed sums are \(z+(u-v)\) and \(z-(u-v)\). At most one belongs to \(Z\): both together with \(z\) would be a proper progression. Let \(D=((Z-z)\cup(z-Z))\setminus\{0\}\). Then \(|D|=m\), and the pair is clean exactly when \(u-v\notin D\). Orient a present comparison from \(u\) to \(v\) when \(z+u-v\in Z\). A directed triangle gives three distinct outputs whose average is \(z\) (their differences sum to zero, and repeated increments would give a progression in \(A\)). A transitive triangle instead gives a parallelogram of outputs \(z,z+d,z+e,z+d+e\), with \(d,e\) its successive directed differences. Both configurations can occur on caps. The argument below uses the signs of repeated differences across several triangles.

**PROVED ON PAPER.** The eight vertices of \(\{0,1\}^3\) have differences in 13 opposite pairs in \(\{-1,0,1\}^3\). No choice of one sign in each pair is progression-free. Flip the coordinate axes so that \(e_1,e_2,e_3\) are chosen. For each \(i\ne j\), choosing \(e_i+e_j\) would give a progression with the chosen sign of \(e_i-e_j\), with midpoint either \(e_i\) or \(e_j\). Thus all three \(-e_i-e_j\) are chosen. Consider the chosen sign of \((1,1,1)\). If it is positive, every corner with exactly one positive coordinate is forbidden: its midpoint with \((1,1,1)\) is a chosen \(e_i\). If it is negative, those same corners are forbidden because their midpoints with \((-1,-1,-1)\) are chosen \(-e_i-e_j\). Therefore all three opposite corners with exactly two positive coordinates must be chosen. Any two have a chosen \(e_i\) as midpoint, which finishes the contradiction.

**COMPUTED.** The independent checker exhausts all \(2^{13}\) sign choices. Every seven-vertex deletion permits a sign selection, and on the full cube exactly one missing unordered comparison is attainable. [Exact checker](../work/phase44_ordered_collisions.py) · [Transcript](../work/phase44_ordered_collisions.log)

**PROVED ON PAPER.** The same obstruction applies to every integer cube
\[
        x+\{0,d_1\}+\{0,d_2\}+\{0,d_3\}\subseteq A,\qquad d_i\ne0.
\]
Indeed the map \(c\mapsto\sum_i c_i d_i\) has no nonzero kernel element in \([-2,2]^3\cap\mathbb Z^3\). If it had one, divide by two if necessary to obtain an odd entry. Each coefficient in this box is a one-coordinate defect \(a+b-2c\) with all three bits in \(\{0,1\}\). At a chosen odd entry the two endpoint bits differ. Exchanging these bits there preserves the defect and changes the physical endpoint difference by \(2d_i\) up to sign. At least one of the two representations would therefore be a proper progression in \(A\). This proves the assertion. In particular all difference vectors in the 13 opposite pairs have distinct nonzero images up to their signs, and every proper progression among the signed vectors stays proper after projection. If all comparisons of the integer cube existed, the selection forced by \(Z-z\) would violate the finite certificate.

## Counted squares

**PROVED ON PAPER.** Let \(H\) be the number of clean unordered pairs, \(g=h(h-1)-2H\), and \(r_d=|\{x\in A:x+d\in A\}|\). For nonzero \(d,e\in D\), let \(q(d,e)\) count ordered square starts \(x\) for which \(x,x+d,x+e,x+d+e\in A\). With \(Q=\sum_{d,e\in D}q(d,e)\), one has
\[
 Q\ \ge\ g^2/m-g-2Hh,\qquad
 Q^2/m^2-Q\ \le\sum_{d,e\in D}q(d,e)(q(d,e)-1)\ \le\ 56Hh^2. \tag{1}
\]
Indeed \(\sum_{d\in D}r_d=g\). For each fixed \(d\), the available ordered pairs of distinct sites in \(A_d=A\cap(A-d)\) number \(r_d(r_d-1)\). Those not counted in \(Q\) have a missing difference \(e\notin D\). A fixed such ordered pair lies in at most \(h\) of the sets \(A_d\). Cauchy–Schwarz on the \(r_d\) proves the first inequality. Cauchy–Schwarz on the \(m^2\) square counts proves the second.

Two distinct starts in the same \((d,e)\) class give a cube with all steps nonzero. It contains at least one clean pair. For a fixed clean pair, assign its smaller and larger input sites to distinct cube vertices in \(8\cdot7=56\) ways. Choose two further vertices once for each such assignment so that the four are affinely independent in the abstract cube. Their physical sites have at most \(h^2\) choices. The resulting four positions determine the start and the three ordered directions uniquely over the rationals. This bounds the number of ordered cubes chargeable to the pair and proves the last inequality of (1).

When \(H=0\), every \(q(d,e)\le1\). Equivalently, each nonzero difference fiber \(A_d\) is Sidon: each ordered nonzero difference in it occurs at most once. Now (1) gives \(g^2/m-g\le m^2\), yielding the claimed complete-matching bound.

For the robust bound, suppose \(h\ge4m^{3/4}\) and \(H<h^6/(4096m^4)\). We have \(4\le h\le n\le m\). Therefore \(g\ge h^2/2\), \(g\le h^2\le h^4/(16m)\), and \(2Hh\le h^4/(2048m)\). The first part of (1) gives \(Q\ge h^4/(6m)>2m^2\). The last two bounds in (1) imply \(H\ge Q^2/(112m^2h^2)\ge h^6/(4032m^4)\), a contradiction.

## Extracting induced matchings from rich outputs

**PROVED ON PAPER.** On any current subset of size \(s\ge4m^{3/4}\), some matching edge has at least \(s^5/(2048m^4)\) clean neighbors. Select it and continue inside those neighbors. Every selected pair is clean. Writing \(s_j\) for the remaining size after \(j\) choices gives, while the size condition applies,
\[
    \log(m/s_j)\le 5^j \left(\log(m/h)+\frac{\log 2048}{4}\right).
\]
Once \(h=n\exp[-O(\sqrt{\log n})]\), every \(j\le(1/(2\log5)-\epsilon)\log\log n\) is allowed for sufficiently large \(n\), for every fixed \(\epsilon>0\). Moreover the argument applies successively after removing the extracted blocks: for that choice of \(j\), the matching can be partitioned into induced \(j\)-edge submatchings except for \(o(h)\) edges. For example stop when the remainder falls below \(h/\log n\); until then the same asymptotic estimate applies. Such a partition refines the output colors, so it does not give an \(n\)-color induced-matching decomposition of all the original rows. [Ruzsa and Szemerédi, 1978](https://www.renyi.hu/~szemered/pub.html)

If the complete table has \(E=\delta n^2\) edges and \(\delta n/2\ge4m^{3/4}\), its equal-output matchings together contain at least \(c\delta^6 n^3\) clean pairs for an absolute \(c>0\). Indeed the roots with \(h_z\ge\delta n/2\) carry at least \(E/2\) rows. Summing the robust bound and using \(\sum_{\rm heavy}h_z^6\ge(E/2)^6/n^5\) proves the estimate. The signs in this calculation refer to outputs in the original graph, including when repeated extraction restricts its input sites.
