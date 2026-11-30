# When does a four-site addition obstruction persist at larger sizes?

**PROVED ON PAPER, with a finite certificate.** The six ordered four-site tables attaining ten true additions are copies of one abstract table \(P\). In its \(k\)-fold power, every collection containing a fixed positive fraction of the genuine rows contains \(P\) for all sufficiently large \(k\). The exact number of copies in the whole power is \((12^k-10^k)/2\). These statements concern the fraction of **genuine rows** retained. The entire relation already occupies just \((10/16)^k\) of its endpoint pairs.

There are also integer addition relations with \(n^2\exp[-O(\sqrt{\log n})]\) genuine rows and zero copies of \(P\): use a three-sphere construction and an injective scalar encoding preserving and reflecting its finite list of addition equations. Conversely there are examples within \(\exp[-o(\sqrt{\log n})]\) of the true maximum where every \(P\)-free subrelation misses a fraction \(1-o(1)\) of the genuine rows. The quantifiers are different and both conclusions hold. [Sphere construction and four-site obstruction](Comparing-addition-counts-with-Behrend-spheres.md) · [Definition of the unrestricted extremum](Counting-addition-rows-by-the-equations-they-force.md)

## The small calculation that determines all powers

**COMPUTED.** Take \(P\) with input lists \(X=(0,1,4,5)\), \(Y=(0,1,3,4)\), output \(Z=(1,4,5,8)\), and edge alphabet \(E=\{(x,y,z):x+y=z\}\). To map these ten equations into any integer target preserving the three roles, choose images \(u,u+a,u+b\) of the first three \(X\)-sites and image \(v\) of the first \(Y\)-site. Substitution in the ten rows forces the three image lists to be
\[
 (u,u+a,u+b,u+a+b),\quad(v,v+a,v+b-a,v+b),\quad
 (u+v+a,u+v+b,u+v+a+b,u+v+2b).
\]
Conversely these lists satisfy all ten equations. In each of the six previously classified tables the \(4^4\) choices give exactly ten homomorphisms constant on each role and two role-preserving isomorphisms. In \(P\) the latter are the identity and simultaneous reversal of each of the three lists. Write \(\iota\) for reversal on the ten edges; it interchanges the edges in five disjoint pairs. [Four-site classification](https://github.com/ReSparkOS/open-math-agents/blob/a4b938b52df45780dbdb1518b55dd291587c6b1a/attachments/0260/T4_certificate.py) · [Independent check](../work/phase43_small_obstructions.py)

**PROVED ON PAPER.** In a tensor power, each coordinate of a homomorphism from \(P\) is independently one of those twelve maps. An embedding is injective in every role precisely when at least one coordinate is an isomorphism. Its ten edges therefore form a *signed combinatorial line*: with \(e\) running through \(E\), each position is fixed at one edge, equals \(e\), or equals \(\iota(e)\), with at least one variable position. Every such line is an embedded \(P\). An image has exactly two parametrizations by its two automorphisms, proving the count. Each of the three lists of \(P^k\) is an ordinary integer cap under radix-32 encoding, and each addition holds exactly when it holds in every coordinate. Thus any induced four-site table with ten edges in this tensor is one of these images.

The density Hales–Jewett theorem implies that a subset of \(E^k\) of any fixed density \(\gamma>0\) includes an ordinary combinatorial line for all sufficiently large \(k\). Such a line is already an embedded \(P\). In fact fix \(h=h(\gamma)\) large enough for the theorem at density \(\gamma/2\). For each choice of \(h\) free coordinates, at least a fraction \(\gamma/(2-\gamma)\) of the \(10^{k-h}\) fibers have density at least \(\gamma/2\). Count a line from each such fiber. One line can be counted in at most \(\binom{k-1}{h-1}\) choices, by fixing one of its active positions. Thus a subrelation of density \(\gamma\) contains at least
\[
       \frac{\gamma}{2-\gamma}\,\frac{k}{h}\,10^{k-h}
\]
distinct copies for \(k\ge h\). This count uses the special product structure. [D. H. J. Polymath, *A new proof of the density Hales–Jewett theorem*](https://annals.math.princeton.edu/2012/175-3/p06)

## The cost of avoiding all copies

**PROVED ON PAPER.** Keep the second input and the output completely. In the first input restrict sites according to the Boolean string recording which coordinates lie in the outer pair \(\{0,5\}\). These restrictions are \(P\)-free exactly when the admitted Boolean strings form an antichain under inclusion. Indeed, within a signed line the outer-pair indicators at active positions are all zero for the two inner first-role sites and all one for the outer two. The resulting strings are strictly comparable. Conversely for any admitted comparable pair, choose the active coordinates to be their difference, and choose fixed edges having the prescribed outer or inner first coordinate elsewhere. This gives all ten edges.

For a uniform genuine row in \(P^k\) the bits are independent Bernoulli variables of parameter \(2/5\), because the four first-role degrees in \(P\) are \(2,3,3,2\). A uniformly random maximal Boolean chain visits an antichain at most once. Hence \(\sum_j |A_j|/\binom{k}{j}\le1\), where \(A_j\) is the admitted part of layer \(j\). Multiplying each term by its binomial-layer probability proves that the exact best surviving proportion in this class is
\[
             \max_j \binom{k}{j}(2/5)^j(3/5)^{k-j}
                    =\Theta(k^{-1/2}).
\]
The best complete layer attains it, even as the other two roles keep all their sites.

For **arbitrary edge deletions**, assign orbit values \(0,\ldots,4\) to the five pairs \(\{e,\iota(e)\}\). For a word of genuine edges sum its coordinate orbit values. On every signed line the sums run through five equally spaced values with positive step equal to the number of active positions. Let \(B\) be a largest five-term-progression-free subset of \(\{0,\ldots,4k\}\). Keeping rows whose sum belongs to \(B+t\) removes every copy. Each word qualifies for exactly \(|B|\) of the \(8k+1\) shifts \(-4k\le t\le4k\). Hence for **any** nonnegative row weights one can keep at least the fraction
\[
             \frac{r_5(4k+1)}{8k+1}
                \ge \exp[-O((\log k)^{1/3})].
\]
This construction selects rows and need not be induced by selecting sites. For uniform rows the logarithmic cost of avoiding \(P\) consequently tends to infinity by density Hales–Jewett, but is at most \(O((\log k)^{1/3})\). [K. O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057)

## Examples close to the unknown extremum

**PROVED ON PAPER.** Start with an actual table attaining \(T(n)\), the maximum number of addition rows of three \(n\)-site integer caps. Tensor it with \(P^k\), using successively large integer radices. At size \(m=4^kn\) this gives \(10^k T(n)\) rows. For each original row, its fiber is a copy of the full \(P^k\) relation. If a subrelation is \(P\)-free, its fraction in each fiber is at most the same quantity tending to zero with \(k\). The conclusion also applies to a subrelation admitting an injective sphere realization of its rows, since the ten equations of \(P\) alone preclude such a realization.

Sampling \(n\) sites independently and uniformly without replacement in each role of an \(m\)-site table retains each row with probability \((n/m)^3\), so \(T(m)\le(4^k)^3T(n)\). The tensor therefore has at least \((10/64)^k T(m)\) genuine rows. Taking \(k\to\infty\) as slowly as desired, with \(k=o(\sqrt{\log n})\), proves the claim about the true maximum. This result does not assert that an exact maximizer contains \(P\).

## An induced spherical restriction for every weighted integer input

**PROVED ON PAPER.** For any three integer lists of at most \(n\) distinct sites each, and any nonnegative weighting on their genuine addition rows, one can restrict the three lists while preserving at least \(\exp[-O(\sqrt{\log n})]\) of the original row weight. Every original row induced on the surviving sites has a simultaneous injective vector realization with all three roles on spheres. The restricted lists are themselves ordinary integer caps. This statement applies to every weighting on every input; the vector realization may acquire additional row equations.

Take integers \(d\ge1\), \(b\ge2\) with \(b^d\ge n\), and put \(q=4b-3\). Independently sample three Haar-uniform vectors \(\theta,u,v\) on \((\mathbb R/q\mathbb Z)^d\). Map integer \(s\) in the respective roles to \(\theta s+u,\theta s+v,\theta s+u+v\). In each coordinate retain only phases at distance strictly less than \(1/4\) from a permitted integer center. The input centers are \(0,\ldots,b-1\) and the output centers \(0,\ldots,2b-2\). Discard multiply occupied vector centers in each role. Finally choose one squared-norm level uniformly and independently in each role, from the integers \(0,\ldots,d(b-1)^2\) for each input and \(0,\ldots,4d(b-1)^2\) for the output, and restrict to those levels.

The phase maps respect all original addition equations. The sum of the three absolute errors is less than \(3/4\), so center labels of surviving rows obey the exact addition equation modulo \(q\) in each coordinate. Both integer sides belong to \([0,2b-2]\) and hence agree ordinarily. Similarly for any internal ordinary midpoint equation, the three phase errors with coefficients \(1,-2,1\) have total absolute value strictly below one. The center midpoint defect, bounded in absolute value by \(4b-4<q\), must vanish ordinarily. A midpoint on a Euclidean sphere has identical endpoints, which are distinct for distinct surviving sites by the unique-center rule.

Fix a genuine row. Per coordinate its input phases are independent uniform, and its output phase is their sum. For any two permitted input centers the admissible errors \((s,t)\) obey \(|s|,|t|,|s+t|<1/4\), with area \(3/16\); the sum center is permitted. Thus the probability of passing the preliminary test in all coordinates is at least \((3b^2/(16q^2))^d\). Even conditional on both full input positions, the slope \(\theta\) is still Haar. The displacement to any competitor in the same role is a nonzero integer multiple of \(\theta\), hence uniform on the whole torus. Its chance of landing inside the specified vector-center box is \((2q)^{-d}\). A union bound over all three roles makes the conditional collision probability at most \(3n/(2q)^d\le3/5\), since \(b/(2q)\le1/5\). Consequently every genuine row survives all tests with probability at least
\[
 \frac{(2/5)(3/256)^d}{(1+d(b-1)^2)^2(1+4d(b-1)^2)}.
\]
Linearity of expectation handles arbitrary row weights. Taking \(d=\lceil\sqrt{\log n}\rceil\), \(b=\max(2,\lceil n^{1/d}\rceil)\) for \(n\ge2\) gives the claimed rate. Thus the impossibility of constant capture on the near-extremal examples coexists with a quantitative universally available induced restriction.

## Independent site sampling and genuine row sampling

**PROVED ON PAPER.** In any table on \(n\) distinct sites per role with \(L>0\) true rows, independent uniform input sites give the success probability \(\delta=L/n^2\). The uniform genuine-row endpoint law is exactly this product law conditioned on success. Its Kullback–Leibler divergence from the product law is \(\log(1/\delta)\). For \(s\) independent genuine rows the divergence is \(s\log(1/\delta)\). Taking independent sites also in the output role gives divergence \(\log(n/\delta)\) per triple. Conditioning the uniform genuine-row law further on a surviving fraction \(\gamma\) costs exactly \(\log(1/\gamma)\) in divergence from the uniform genuine-row law.

In the complete \(P^k\) tensor the exact probability that three independently sampled uniform four-site subsets contain a ten-row table is
\[
              \frac{12^k-10^k}{2\binom{4^k}{4}^3}.
\]
Indeed each copy has a unique support triple and any such supports carry at most ten rows by \(T(4)=10\). In contrast, ten uniformly sampled genuine rows *without replacement* form an optimal table with probability \((12^k-10^k)/(2\binom{10^k}{10})\). Neither sampling convention models a procedure that deliberately grows a connected pattern.

**COMPUTED.** At \(k=2\), direct integer homomorphism enumeration found 100 constant maps and 44 injective ones, or 22 distinct copies. The referee checks the predicted signed-line counts through \(k=4\), all orbit-symmetric choices through \(k=3\), and the five-term progression in the edge-orbit sum on every line checked. [Checker](../work/phase43_small_obstructions.py) · [Transcript](../work/phase43_small_obstructions.log)
