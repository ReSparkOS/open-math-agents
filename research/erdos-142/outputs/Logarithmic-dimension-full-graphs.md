# Full progression-free scalar graphs have logarithmic maximum dimension

**PROVED ON PAPER.** Let \(D(p)\) be the largest \(d\) for which there is a function \(f:\mathbb F_p^d\to\mathbb F_p\) whose full graph contains no nonconstant three-term arithmetic progression. For odd primes tending to infinity,
\[
 (0.14279-o(1))\log_2 p\ \le\ D(p)\ \le\ (4.02+o(1))\log_2 p.
\]
The lower bound comes from four explicit probes per coordinate and one coloring of the whole domain. The upper bound is a consequence of the Ellenberg–Gijswijt theorem. This determines the order of growth of this graph parameter. This note makes no claim of bibliographic priority. A coefficient greater than \(0.208565\) in the lower estimate would improve our ordinary-integer result by the transfer below. The result here leaves that question open. [Integer theorem](Ridge-fine-integer-lower-bound.md) · [Ellenberg–Gijswijt](https://arxiv.org/abs/1605.09223)

## A separated embedding without a random matrix

**PROVED ON PAPER and COMPUTED.** There is also an explicitly evaluable separable construction of the same logarithmic order, with smaller leading factor \(1/(8\log_2 3)\). At the prime \(2^{521}-1\) it gives a function on 39 input coordinates. It uses one summed digit norm and does not need to find covering translates. [Formula and verifier](Explicit-logarithmic-scalar-graph.md)

Put \(M=\lceil p^{1/4}\rceil\). Send a field element \(u\) to the four coordinates
\[
 \psi(u)=(u,Mu,M^2u,M^3u)/p\pmod1 .
\]
This is an additive map into four copies of the circle. For each nonzero \(u\), at least one coordinate has circle distance from zero at least \(1/(2M)\). Otherwise let \(a_j\) be the centered representative modulo one of \(M^ju/p\). For \(j=0,1,2\), the inequality \(|Ma_j|<1/2\) gives \(a_{j+1}=Ma_j\). Hence \(|a_0|<1/(2M^4)\le1/(2p)\), impossible for a nonzero residue. Apply \(\psi\) separately in all \(d\) inputs. Distinct field vectors now have images at distance at least \(1/(2M)\) in some output coordinate.

**LEAN-CHECKED.** The separation lemma also holds for an arbitrary positive modulus and \(p\le2M^4\). For every nonzero residue \(z\) and arbitrary integer representatives \(a_i\) of \(M^iz\), \(0\le i<4\), some \(2M|a_i|\ge p\). The proof and its axiom report are provided. [Four-probe theorem](FourProbeSeparation.lean) · [Axiom report](../work/phase31_four_probe_lean.log)

Use a measurable planar torus tile \(T\) of area at least \(\theta\), with \(0\le H\le K\) and
\[
 H(x)+H(z)-2H(y)\ \ge\ \|x-z\|_2^2
\]
on any modular midpoint triple in \(T\). The chord uses ordinary unit-square representatives and hence dominates each squared circle coordinate distance. The 358-trapezoid witness supplies these hypotheses with \(\theta=0.297134891171\) and fixed finite \(K\). [Checked height](RidgeTile.lean) · [Checked area](RidgeFineHeadline.lean)

Form \(2d\) independent tile blocks in the \(4d\)-torus. Translate the embedded group by a Haar-uniform offset. Each group element lies in \(T^{2d}\) with probability at least \(\theta^{2d}\), so fix an offset retaining at least \(p^d\theta^{2d}\) points. Partition their summed heights in \([0,2dK]\) into half-open intervals of width \(1/(16M^2)\), at most \(1+32dKM^2\) bins. Take the heaviest. For a proper progression in this bin, its distinct endpoints have a squared coordinate separation of at least \(1/(4M^2)\), whereas the summed midpoint gain is less than \(1/(8M^2)\). This contradicts the tile inequality. The resulting cap in the input group has density
\[
 \delta\ \ge\ \frac{\theta^{2d}}{1+32dKM^2}.
\]

## Turning the cap into a function everywhere

For any finite additive group of size \(V\) with a cap of density \(\delta\), at most \(\lceil(1+\ln V)/\delta\rceil\) translates suffice to cover the group. Independent uniform translates leave fewer than one uncovered point in expectation. Color each point by its first covering translate. Every color class is a cap.

The field \(\mathbb F_p\) has a cap of size \(p^{1-o(1)}\). For instance, take an ordinary Behrend cap in \([0,\lfloor p/2\rfloor)\); no nonzero multiple of \(p\) can occur as its integer midpoint discrepancy. Assign a different element of this one-dimensional cap to each color. If three points of the function graph formed a progression, their three output tags would be equal, and the inputs would form a progression inside one color. This forces all three inputs equal. [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331)

Write \(L=\log_2p\), \(b=\log_2(1/\theta)\) and \(d=\lfloor\lambda L\rfloor\). The logarithm to base \(p\) of the required number of colors is at most \(1/2+2b\lambda+o(1)\). Every fixed \(\lambda<1/(4b)\) works for all sufficiently large primes. For the specified rational area floor \(1/(4b)=0.142791045226\ldots\). Even the elementary half-square tile gives \(1/8\) as the limiting lower coefficient, with \(H(x)=2\|x\|^2\). It satisfies the required gain because a modular row in the open half-square is ordinary.

There is a direct converse to the coloring criterion up to subpolynomial factors in density. Every full scalar graph with domain size \(p^d\) has an output fibre with at least \(p^{d-1}\) inputs, itself a cap. Conversely an input cap of density at least \((2+d\ln p)/r_3(\mathbb F_p)\) suffices by the preceding covering argument. For \(d=O(\log p)\) these bracket the necessary density \(p^{-1}\) and a sufficient density \(p^{-1+o(1)}\). At the exact threshold the subpolynomial factor can matter.

## Why logarithmic is also an upper bound

If the graph exists, take its Cartesian power \(t\). This gives a cap of size \(p^{dt}\) in \(\mathbb F_p^{(d+1)t}\). Ellenberg–Gijswijt bounds the latter by \(3(pJ_p)^{(d+1)t}\), with
\[
 J_p\le\frac1p\,s^{-(p-1)/3}(1+s+\cdots+s^{p-1})\qquad(0<s<1).
\]
Take \(t\)-th roots and let \(t\to\infty\), obtaining \(1/p\le J_p^{d+1}\). Fix \(u=43/20\) and take \(s=e^{-u/p}\). The bound on \(J_p\) converges to \(e^{u/3}(1-e^{-u})/u<0.841435\); the strict numerical bound has a rational Taylor certificate. Hence \(d+1\le(4.02+o(1))\log_2p\). [Primary theorem](https://arxiv.org/abs/1605.09223) · [Rational exponential certificate](../work/phase10_group_constants.py)

## What would improve the integer coefficient?

With \(d\sim\lambda\log_2p\), a full graph gives \(p^d\) integers in \([0,(2p-1)^{d+1})\) by writing all field coordinates as digits. Ordinary midpoint sums have no carries. The resulting coefficient is \((1+\lambda)/\sqrt{\lambda}\). The lower root of the comparison with \(2.646363597\) is \(0.208564683535\ldots\); any guarantee strictly above that root allows restriction to a smaller dimension if needed. A quarter gives coefficient \(5/2\). All sufficiently large primes, or one suitable prime in each sufficiently large dyadic interval, suffice for all large integers. [Full transfer and interval averaging](Compressed-finite-field-graphs.md)

**PROVED ON PAPER.** A partial graph already suffices. In fact, any cap of size \(p^{d-\eta+o(1)}\) in \(\mathbb F_p^{d+1}\) gives coefficient \((1+\lambda+\eta)/\sqrt{\lambda}\) by the same encoding. At \(\lambda=1/4,\ \eta=1/16\) the result would be \(21/8=2.625\). Thus the next test can allow a polynomial fraction of the input points to be missing. To see the relationship with partial graphs, take a cap \(S\) of size \(s\) and project in a uniformly random one-dimensional direction. There are \(D=(p^{d+1}-1)/(p-1)\) possible directions, and a given pair of distinct points collides in exactly one. Some projection therefore has sum of squared fibre sizes at most \(s+s(s-1)/D\). Cauchy–Schwarz shows that one can keep at least \(sD/(D+s-1)\) distinct inputs, selecting one cap point above each. In particular when \(s\le p^d\), at least half survive. The dimension result above and the two Lean rebuilds leave the ordinary-integer lower coefficient at \(2.646363597\) and the full asymptotic unresolved.

## Distinct primes remove the integer digit cost

**PROVED ON PAPER.** Use distinct odd input primes \(q_1,\ldots,q_d\in(p,2p]\), with output prime \(p\). For all sufficiently large \(p\), the prime number theorem supplies more than \(d=O(\log p)\) such primes. In each coordinate use the four probes for its own \(q_i\). All probe radices are at most \(\lceil(2p)^{1/4}\rceil\). The same translation, height and coloring proof gives a full progression-free graph on the product of the input groups for every fixed \(\lambda<1/(4b)\).

Write \(V=\prod_i q_i\). By the Chinese remainder theorem the graph is a cap inside a *cyclic* group of order \(pV\), of exact density \(1/p\). Distinct elements in \([0,pV)\) give distinct residues. An ordinary progression in its representatives would thus give a nonconstant modular graph progression. As \(\log_2(pV)=(\lambda+o(1))L^2\), the resulting coefficient is \(1/\sqrt{\lambda}\), with no factor \(1+\lambda\). The averaging over cyclic intervals used in the equal-prime note again extends suitable dyadically frequent examples to every sufficiently large integer. [Earlier coprime height constructions](Coprime-height-constructions.md)

This gives a sharper target for distinct moduli. For example, a uniform guarantee at **\(\lambda=3/20\)** would give coefficient \(\sqrt{20/3}=2.581988897\ldots\). The proven lower slope \(1/(4b)\) gives \(2\sqrt b\) in the limit, precisely the coefficient of the input tile. Improving that slope by a fixed positive amount for the mixed-prime construction would improve the limiting integer coefficient. The polynomial-method upper bound for a common prime does not transfer to a product of distinct characteristics.

There is a converse that explains why recovering the present coefficient this way is possible. Suppose one starts with any integer bound of coefficient \(c\). Take a cap in the first half of \([0,V)\); it remains a cap modulo \(V\) with density at least \(2^{-(c+o(1))\sqrt{\log_2 V}}\). Use translates to color the full cyclic input, and assign the colors distinct elements of a one-dimensional cap modulo \(p\). The palette of size \(p^{1-o(1)}\) suffices whenever \(c\sqrt{\lambda}<1\). Thus improving the mixed-prime result needs a genuinely stronger cap or a graph that uses different output labels more efficiently. This application recovers the square-root exponent of the original integer estimate.

**COMPUTED.** The companion checks four-probe separation on specific primes, examples of the height and coloring construction, and numerical comparisons. The general finite-field theorem here is a paper proof using a Lean-checked tile input. [Checker](../work/phase31_field_dimension.py) · [Transcript](../work/phase31_field_dimension.log)
