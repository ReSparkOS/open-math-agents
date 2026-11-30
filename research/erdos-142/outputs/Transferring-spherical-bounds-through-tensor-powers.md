# Which sphere bounds transfer through tensor powers?

**PROVED ON PAPER.** Fix three finite integer lists \(X,Y,Z\), each of size at most \(n\), and \(E\) designated rows \(x+y=z\). For every \(k\ge1\) one can retain \(E^k/\operatorname{poly}_{X,Y,Z}(k)\) actual rows of their Cartesian power on three integer spheres. All three spheres can be centered at zero and have the same squared radius. This proves an exponential-rate statement for a fixed input. The dependence on the input matters when estimating \(T(n)\), the largest number of additive rows on three independently progression-free \(n\)-site lists. A uniform radix version below quantifies that dependence. [Definitions and finite sphere comparisons](Comparing-addition-counts-with-Behrend-spheres.md)

### The exact finite loss

**PROVED ON PAPER.** Suppose a vector labeling of the three lists has retained \(E_0\) designated rows, is injective in every role, and the nonnegative integer squared norms in each role have range at most \(H\). Each role in the \(k\)-fold product has at most \(1+kH\) possible squared norms. If \(S_0(N)\) is the maximum number of literal vector sums among three \(N\)-site lists on a common origin-centered integer sphere in unrestricted dimension, then

\[
          E_0^k\ \le\ (1+kH)^3 S_0(n^k). \tag{1}
\]

Partition the rows by the three output norms of their role vectors in the product, and choose a largest part. For its squared norms \(S_X,S_Y,S_Z\), append three mutually orthogonal coordinate blocks. On the three roles use constants \((u,0,u)\), \((0,v,v)\), and \((w,-w,0)\) in those blocks, respectively, with \(\|u\|^2=S_Y,\ \|v\|^2=S_X,\ \|w\|^2=S_Z\). The squared norms are now all \(S_X+S_Y+S_Z\) and all sums survive. For each nonnegative integer squared norm a vector of that many ones suffices. One may keep this adjustment in twelve dimensions by the four-square theorem. If necessary append a block \((e,0,e)\) and orthogonal blocks \((0,e,e),(e,-e,0)\) to add two to each squared norm. Given any positive squared norm so obtained, arbitrarily many distinct integer points of it can be added to each role by using disjoint new coordinate blocks. This pads all three sizes to exactly \(n^k\). Nothing in (1) demands that the original roles be caps.

Unchanged scalar labels \(|x|,|y|,|z|\le M\) give \(H=M^2\). Alternatively take individual squared-norm types: if a role has \(p\) different base norms then at most \(\binom{k+p-1}{p-1}\) histograms occur, so one may use the smaller of this number and \(1+kH\), separately by role. The original data can be any fixed finite size or diameter in the \(k\)-th-root limit. Taking that limit at fixed \(n\) removes every fixed positive power of \(k\). It also removes a proposed spherical loss \(e^{-c(\log n^k)^a}\) for \(0<a<1\), since its \(k\)-th root tends to one. A quantitative transfer needs control before this limit.

For a genuinely useful restricted case, if a family of \(n\)-site inputs admits such vector labelings losing at most \(e^{o((\log n)^a)}\) in designated row count and with \(\log(1+H)=o((\log n)^a)\), already \(k=1\) in (1) transfers a spherical upper bound \(S_0(n)\le n^2e^{-(c+o(1))(\log n)^a}\) with the same leading \(c\). The same conclusion holds with the logarithms of the three numbers of distinct base norms in place of their ranges. This is a sufficient condition on a family of labelings, with no established uniform result for arbitrary cap inputs.

### A bound independent of the original diameter

**PROVED ON PAPER.** For any integers \(b\ge2,d\ge1,k\ge1\) with \(Q=b^d\ge n\),

\[
 \frac{3E}{32}\ \le\
     2^d(1+4kd b^2)^{3/k} S_0(n^k)^{1/k}.                 \tag{2}
\]

First use the [cyclic indexing lemma](How-many-midpoint-rows-fit-one-group-table.md) with order \(Q\) to retain at least \(3E/32\) genuine rows as additional congruences in injective index labels. Replacing each label by its representative in \([0,Q)\) may introduce new rows, which can be ignored. Express each label in \(d\) base-\(b\) digits. Within the retained congruences one of the \(2^d\) complete binary carry words, including the final wrap, occurs on at least a \(2^{-d}\) fraction. On a fixed word \(c_0=0,c_1,\ldots,c_d\), each additive digit relation is
\[
                 x_i+y_i=z_i+bc_{i+1}-c_i,\qquad 0\le i<d.
\]
Add this common correction vector to every output label. The row equations now hold coordinatewise. Every coordinate has absolute value at most \(2b\), so \(H\le4db^2\) suffices. Equation (1) proves (2). Using order \(Q>n\) for the indexing leaves the original list sizes unchanged.

For example take \(1\le k\le\log n\), \(d=\lceil\sqrt{\log n/k}\rceil\) and \(b=\lceil n^{1/d}\rceil\), with \(b\ge2\). Under a hypothesized estimate \(S_0(N)\le N^2e^{-c(\log N)^a}\), (2) gives
\[
 \log(n^2/E)\ \ge\
 c k^{a-1}(\log n)^a-O\!\left(\sqrt{\log n/k}
                +1+\frac{\log(2k\log n)}{k}\right).          \tag{3}
\]
For \(a=1/2\) the principal error and desired gain have the same scale for every such \(k\). More fundamentally the entire derivation also applies to \(X=Y=[0,n)\) and the \(n\) central sums as \(Z\). Those lists have \(\lceil3n^2/4\rceil\) rows and diameter \(O(n)\). Consequently this conversion plus a *consistent* size-only hypothesis on spheres cannot by itself deduce any upper bound \(o(n^2)\) on arbitrary input rows: the interval control would contradict that deduction. To use the input cap condition, further information must enter the argument.

### What simultaneous norm types can save

**PROVED ON PAPER.** Suppose at some stage each role has mass at most \(N\) and is divided into at most \(P\) norm layers of sizes \(a_i,b_j,c_l\). Let \(w_{ijl}\) count the designated rows between those layers. Then
\[
 w_{ijl}\le S_0(a_i b_j c_l)^{1/3},\qquad
 \sum_{ijl}(a_i b_j c_l)^{2/3}\le N^2P.                 \tag{4}
\]
For the first inequality negate the output role and write each row as a zero-sum triple. Use the three cyclic permutations of the roles in three independent blocks. Every role in the resulting product now has size \(a_i b_j c_l\) and the same squared norm, while each of the \(w_{ijl}^3\) triples survives. Negate the final product output back to an additive equation. For the second inequality use \(\sum_i a_i^{2/3}\le N^{2/3}P^{1/3}\) and multiply over roles. Empty products can be omitted from (4).

This gives an exact adjustable trade for \(1\le M\le N^3\). With \(F(M,N)=\max_{M\le m\le N^3}S_0(m)/m^2\) over integers,
\[
        \sum_{ijl}w_{ijl}\ \le\
        P^3 M^{2/3}+N^2P F(M,N)^{1/3}.                  \tag{5}
\]
The first term pays for small layers using \(w_{ijl}\le(a_i b_j c_l)^{2/3}\), which follows by taking the geometric mean of the three pair-count bounds. The large-layer term pays for only one effective layer count in exchange for comparing with the spherical density at the product size. These estimates give a second alternative to conditioning on a single joint type. They also apply to the interval control above.

### Can rich cap rows have one unusually common carry word?

**PROVED ON PAPER.** For any subset of \(E>0\) designated pairs in a cyclic \(Q=b^d\) chart of injective labels, the most frequent complete carry word has relative mass at most
\[
             \frac{Q^2}{E}\left(\frac{b+1}{2b}\right)^d. \tag{6}
\]
At every position the two possible next-carry counts, for a fixed incoming carry, are \(b(b+1)/2\) and \(b(b-1)/2\). Multiplying them counts exactly the unrestricted digit pairs producing a given complete word. Restricting to designated pairs cannot increase the count. This upper bound continues to hold after any common invertible modular dilation and independent role translations that respect the addition law.

For a family of actual cap controls, take a Behrend cap \(A\subset[0,\lfloor Q/8\rfloor)\) of size \(Q\exp[-O(\sqrt{\log Q})]\). A most frequent \(a+b-c\), \(a,b,c\in A\), occurs at least \(|A|^3/O(Q)\) times. Taking \(X=Y=A,\ Z=A+t\) for this defect gives genuine rows and internally progression-free lists. Negative residues, if present, may be read modulo \(Q\) for (6). The original ordinary equations suffice. Thus \(E=Q^2\exp[-O(\sqrt{\log Q})]\) as a lower bound. For \(d/\sqrt{\log Q}\to\infty\) the negative logarithm of every carry-word fraction is at least \(d\log(2b/(b+1))-O(\sqrt{\log Q})\). In particular a loss \(e^{o(\sqrt{\log Q})}\) from selecting one word is impossible in this regime, even for the best compatible modular changes of coordinates. This addresses the fine-digit choice that reduces the norm range in (2). Pooling many differently corrected carry words on one sphere remains a different question. [Behrend's original lower construction](https://doi.org/10.1073/pnas.32.12.331)

**COMPUTED.** The standard-library replay checks the common-origin padding construction on selected tensor norm triples, the three-role size symmetrization by direct vector addition, and every full carry-word count on small complete boxes. [Exact checker](../work/phase43_sphere_tensor.py) · [Transcript](../work/phase43_sphere_tensor.log)
