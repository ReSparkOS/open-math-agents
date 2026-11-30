# What nested density tests can miss in a near-maximum integer cap

**PROVED ON PAPER.** Let \(r=r_3(N)\), take any prime \(2N<p<4N\), and put \(\beta=r/p\). Fix \(0<\eta\le1/4\). One can retain at least \((1-\eta)r/4\) points of an ordinary progression-free set on \([0,N)\), while meeting the following tests simultaneously. The inequality for each test \(S\subseteq[0,N)\) is
\[
  (1-\eta)\beta|S|\le |A\cap S|\le(1+\eta)\beta|S|.
\]

| Tests specified before choosing the set | Smallest tested cardinality sufficient |
|---|---:|
| Every location and every length of a progression whose common difference is in a prescribed list of \(K\) nonzero residues modulo \(p\) | \(m_D\ge 120\,\eta^{-2}\sqrt{Kp/\beta}\) |
| Every member of each of \(J\) prescribed nested chains of arbitrary sets, with unrestricted chain depth | \(m_C\ge1024\,J/(\beta\eta^3)\) |

The displayed constants suffice when \(\beta N\ge8/\eta^2\) and \(\eta m_D\ge32\) for a nonempty direction list. A size threshold above the ambient size makes that class of tests vacuous. Include difference one to test ordinary consecutive intervals. The chains may skip sizes and use different sets at each level. An adaptive walk may choose any of the covered progressions after examining the complete set. With both parent and child above the corresponding thresholds, their densities differ by a factor at most \((1+\eta)/(1-\eta)\), regardless of their size ratio. The count on \([0,N)\) itself satisfies the same estimate, giving the comparison to the chosen set's own density.

At fixed \(\eta\) and \(K=N^{o(1)}\), the first scale is \(N^{1/2+o(1)}\). For a bounded number of predetermined chains the second is of order \(N/r_3(N)\), the reciprocal extremal density. This uses the classical consequence \(r_3(N)=N^{1-o(1)}\) of the lower construction. The earlier scrambled-fibre theorem controlled many more directions and general Bohr sets above a threshold near \(N\) when retaining leading logarithmic size. Here the directions or chains are prescribed, the sizes extend considerably further down, and the retained cardinality is within an absolute constant of the true maximum. [Earlier fibre result](Near-extremal-caps-with-uniform-Bohr-densities.md) · [Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1](https://arxiv.org/abs/2406.12290)

## Affine images preserve the progression exclusion

Choose a maximum \(T\subseteq[0,N)\). In \(\mathbb F_p\), it has only constant modular progressions, since for \(x,y,z\in T\) the ordinary residual \(x+z-2y\) has absolute value less than \(p\). Choose \(g(x)=ax+b\) uniformly among the \(p(p-1)\) affine permutations, set \(G=g(T)\), and finally put \(A=G\cap[0,N)\). Each \(G\) is a modular cap and each restriction \(A\) is an integer cap.

For any fixed \(S\subseteq\mathbb F_p\) of cardinality \(m\), let \(X=|G\cap S|\). Every one-point inclusion has probability \(\beta\). Every ordered pair of distinct points is included with probability \(r(r-1)/(p(p-1))\), by unique affine interpolation between ordered pairs. Hence
\[
 \mathbb E X=\beta m,\qquad
 \operatorname{Var}X=\beta(1-\beta)m\,\frac{p-m}{p-1}\le\beta m .
\]
Chebyshev bounds the chance of failure at relative tolerance \(t\) by \(1/(t^2\beta m)\). In particular the density test for \([0,N)\) fails with probability at most \(1/(\eta^2\beta N)\le1/8\). On success \(|A|\ge(1-\eta)\beta N>(1-\eta)r/4\).

## One direction controls all positions and scales

A nonzero \(d\) orders the \(p\)-cycle as \(0,d,2d,\ldots\). For \(m_D\le p\), put \(b=\lfloor\eta m_D/16\rfloor\), so \(\eta m_D/32\le b\le\eta m_D/16\). Partition this cyclic order into at most \(p/b\) consecutive blocks, each of size between \(b\) and \(2b\), by merging any incomplete last block with its predecessor. Test each at tolerance \(\eta/2\). Over all \(K\) directions, the failure probability is at most
\[
       \frac{4Kp}{\eta^2\beta b^2}
       \le\frac{4096Kp}{\eta^4\beta m_D^2}.
\]
At the displayed threshold this is at most \(4096/14400\).

Every progression of size \(m\ge m_D\) in such an order is between its union of internal blocks and its union of intersecting blocks. These two covers lose or gain at most \(4b\) sites relative to the progression, including for wrapped intervals. Thus its upper relative deviation is at most \(\eta/2 + (1+\eta/2)4b/m\le\eta\), with the lower side bounded in the same way. An ordinary integer progression of that difference inside \([0,N)\) is one of these cyclic intervals in the indicated order. The proof tests only one partition per direction, even when the lengths, origins, and nesting are chosen from the data.

## A prescribed chain reaches almost to individual occupied points

In each chain group the sets with cardinality at least \(m_C\) according to the half-open size bands
\[
 [m_C(1+\eta/4)^j,\ m_C(1+\eta/4)^{j+1}),\qquad j=0,1,\ldots.
\]
For every nonempty band test its smallest and largest members at tolerance \(\eta/4\). By nesting every count in the band lies between those two counts. Dividing by the intermediate cardinality gives a ratio between \((1-\eta/4)/(1+\eta/4)\) and \((1+\eta/4)^2\), inside \([1-\eta,1+\eta]\).

The total probability of a failed endpoint test on all chains is at most
\[
 \frac{32J}{\eta^2\beta m_C}\sum_{j\ge0}(1+\eta/4)^{-j}
 \le \frac{136J}{\eta^3\beta m_C}.
\]
Together the three failure probabilities are less than one, proving simultaneous existence. For a data-dependent decision tree the chain estimate applies to its predetermined collection of possible paths. The direction estimate only charges the number of possible cumulative physical differences, even if the number of paths using them is enormous.

## Every long ordinary progression, including its choice of direction

**PROVED ON PAPER.** On the integer interval a progression of cardinality at least \(m\ge2\) has positive common difference at most \(\lfloor(N-1)/(m-1)\rfloor\), after reversing its order when needed. Thus the direction list can include **every possible ordinary progression** above this size. For fixed \(\eta\), a set of cardinality greater than \((1-\eta)r_3(N)/4\) can simultaneously have near-average density on every ordinary progression above a common threshold \(m_N=N^{2/3+o(1)}\), specified below.

Explicitly, for \(b=\lfloor\eta m/16\rfloor\), fix one such difference \(d\) and partition each residue class modulo \(d\) inside \([0,N)\) into consecutive blocks of sizes in \([b,2b]\). Classes shorter than \(m\) can be ignored. Their combined contribution is at most \(N/b\) blocks. The argument above now bounds the one-direction failure probability by \(4096N/(\eta^4\beta m^2)\). Summing over at most \(2N/m\) positive differences gives
\[
 \Pr\!\left(\exists P\subseteq[0,N)\text{ an ordinary progression},\
 |P|\ge m,\ \left|\frac{|A\cap P|}{\beta |P|}-1\right|>\eta\right)
 \ \le\ \frac{8192N^2}{\eta^4\beta m^3}.
\]
For instance \(m^3\ge32768N^2/(\eta^4\beta)\), \(m\le N\), \(\eta m\ge32\) suffice with failure probability at most \(1/4\). This event includes the density test for \([0,N)\) itself. In particular an adaptive ordinary-progression search cannot force a factor greater than \((1+\eta)/(1-\eta)\) between any two sets of this class. This assertion compares densities of sets nested by the search too.

## Information needed to learn an adaptive direction

**PROVED ON PAPER.** There is a related direction-selection problem on the **restricted integer input** for which a macroscopic density increment really exists. The permitted test sets here are \(S=P\cap[0,N)\) where \(P\) is a cyclic progression in \(\mathbb F_p\). Such intersections can be unions of ordinary progressions. For a fixed direction \(d\), order all \(p\) residues cyclically by increments of \(d\) and erase every residue outside \([0,N)\). The resulting cyclic order has \(N\) sites, and each \(S\) is a contiguous cyclic interval in it. Partitioning this order as before gives the one-direction failure estimate \(4096N/(\eta^4\beta m^2)\) for all such \(S\) of cardinality at least \(m\).

Condition the random affine input on \(\mathcal H=\{(1-\eta)\beta N\le|A|\le(1+\eta)\beta N\}\) and write \(\alpha_A=|A|/N\). Its conditioning probability is at least \(1-1/(\eta^2\beta N)\). For any randomized algorithm returning a direction \(D\in\mathbb F_p^\times\), let \(s\) be its conditional probability of success. Success means that some allowed \(S\) of that direction has \(|S|\ge m\) and density greater than \(\alpha_A(1+\eta)/(1-\eta)\). Set
\[
 q=\min\!\left(1,\frac{4096N}{\Pr(\mathcal H)\eta^4\beta m^2}\right).
\]
For every fixed \(d\), the conditional probability of success in direction \(d\) is at most \(q\), because success would give upper deviation exceeding \(\eta\) from \(\beta\). Let \(P\) be the conditional joint law of \((A,D)\), and \(Q=P_A\otimes P_D\). Under \(Q\), averaging the fixed-direction estimate gives success probability at most \(q\), even with a nonuniform or randomized output on all directions. Applying the log-sum inequality on the success event and its complement gives, in nats,
\[
 I(A;D)\ =\ D_{\rm KL}(P\Vert Q)\ \ge\ s\log(1/q)-h_2(s),
 \qquad h_2(s)=-s\log s-(1-s)\log(1-s).
\]
The law here is conditional throughout. Dividing by \(\log2\) gives the statement in bits.

For a concrete nonvacuous scale take \(\eta=1/20\), \(m=\lfloor N/8\rfloor\), and \(N\) sufficiently large. Write \(g(x)=ax+b\). The set \(S=g([0,N))\cap[0,N)\) contains every element of \(A\). Its mean cardinality is \(N^2/p\); its variance is at most \(N^2/p\) by the same two-point calculation, applied to \([0,N)\) in place of \(T\). Except with probability at most \(4p/N^2<16/N\), its size lies between \(N^2/(2p)>N/8\) and \(3N^2/(2p)<3N/4\). Its density then exceeds \(4\alpha_A/3\), which exceeds the success threshold. Consequently an exhaustive algorithm receiving **only \(A\)** succeeds with probability at least \(1-16/(N\Pr(\mathcal H))\) under the conditional law. At this scale \(q=O(1/r_3(N))\), so every algorithm with success probability \(s\) must satisfy
\[
 I(A;D)\ge s\log r_3(N)-O(1).
\]
For success tending to one this is \((1-o(1))\log N\). The matching elementary upper bound is \(I(A;D)\le\log(p-1)=\log N+O(1)\). On this same macroscopic scale, the ordinary-progression result above gives vanishing probability of any such gain in a **single ordinary progression**, which explains the role of the restricted cyclic test domain.

## What the construction leaves visible

Before restricting to \([0,N)\), \(G\) lies entirely in the progression \(g([0,N))\) of length \(N\). Along that progression its density is \(r/N>2\beta\). Its direction depends on the chosen affine map. After restriction this gives support on the intersection of that modular progression with \([0,N)\); this intersection need not be a single ordinary progression. The construction cannot rule out a density increment in a direction selected using arithmetic information about the set and outside the preassigned list. It gives no new upper estimate for \(r_3(N)\).

**COMPUTED.** An exhaustive finite check finds \(r_3(12)=6\), takes a maximizing set into \(\mathbb F_{29}\), and verifies the modular progression exclusion for all 812 affine images. The first and second moments agree exactly with the formulas above on 457 test sets, including nested sets and progressions in several directions. The scale and probability statements above are the paper argument. [Finite referee](../work/phase30_multiscale_referee.py) · [Transcript](../work/phase30_multiscale_referee.log)

**COMPUTED.** A separate finite test checks that clipped cyclic progressions are intervals in all 28 induced orders for \(N=12,p=29\). On the 540 affine samples with two or three retained sites, a deterministic direction search given only the restricted set always finds density above \(3\alpha_A/2\) on at least six sites. The largest success probability of any fixed direction is \(259/270\). Exact rational arithmetic verifies the exponentiated information inequality for that finite experiment. [Finite information checker](../work/phase30_multiscale_information.py) · [Output](../work/phase30_multiscale_information.log)
