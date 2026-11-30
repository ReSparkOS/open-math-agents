# Testing an integer midpoint relation by sampling digits

**PROVED ON PAPER.** Fix \(0<\epsilon<1/8\). Given a sufficiently large \(m\)-point ordinary progression-free set in the integers, let \(w\) be its number of unordered opposite-parity pairs whose midpoint rounded down belongs to the set. There are three lists \(X,Y,Z\) of base-16 words of a common length \(k=O_\epsilon(\log m)\), each with between \(m/3\) and \(2m/3\) words, with the properties below. The absolute constants in the row count allow arbitrary input diameter.

For a triple of words \(u,v,s\) reject digit \(i\) when
\[
                   (u_i+s_i-2v_i)\bmod 16\notin\{0,1,15\}.
\]

* Among triples in \(X\times Y\times Z\), at least \(w/256\) pass **every** digit. The triples passing everywhere are exactly the ordinary midpoint identities \(u+s=2v\) among the integer representatives. Every other triple is rejected at at least \((5/8-\epsilon)k\) digits. Any two entries of a passing triple determine the third.
* Within **each** of \(X,Y,Z\), every nonconstant triple is rejected at at least \((5/8-\epsilon)k\) digits, including triples with a repeated endpoint. Constant triples pass everywhere.
* Any two distinct labeled sites in the three lists differ in at least \((15/16-\epsilon)k\) positions. In particular the three lists are disjoint.

The words encode an actual integer cap whose sites have low tags \(0,4,9\). Its entire rounded-midpoint incidence relation is the indicated transversal relation, with the two endpoint orders identified. Its diameter is polynomial in \(m\) for fixed \(\epsilon\). For example, with \(\epsilon=1/16\), an incorrect triple fails at least \(9/16\) of the coordinates. Independently sampling \(h\) uniformly chosen digit positions misses all its violations with probability at most \((7/16)^h\). The test has zero error on a true triple. The fixed fraction retained concerns **number of rows**, not density in the longer physical interval.

### What would improve the unrestricted upper bound?

**PROVED ON PAPER.** An upper bound \(L\le m^2\exp[-c(\log m)^a]\) on the number \(L\) of all-pass triples for these list sizes and logarithmic word lengths, even restricted to instances with the stated distance and rejection guarantees, gives the same logarithmic power for unrestricted rounded counts. A bound on all abstract word lists with these promises would suffice as well. This follows from the constant loss in the construction and the [rounded-midpoint equivalence](Rounded-midpoints-and-the-original-progression-count.md). Bounding \(L\) remains open. The length of the code and the ordinary density of its integer realization do not by themselves bound \(L\) at the required scale.

### Three affine images and one ordinary interval

**PROVED ON PAPER.** By [quadratic compression](Quadratic-intervals-for-rounded-midpoint-counts.md), first take an \(m\)-point cap \(A\subset[0,288m^2)\) with \(W(A)\ge w/32\). If the input already has this span that preliminary loss can be omitted. Choose \(k=C_\epsilon\lceil\log(m+2)\rceil\), rounding up to an integer, and a prime \(16^k/2<p<16^k\). Take \(C_\epsilon\) sufficiently large that \(p>2\operatorname{diam}(A)+2\) and that the concentration estimates below apply.

Choose a uniform nonzero \(a\in\mathbb F_p\) and independent uniform \(b_0,b_1\in\mathbb F_p\). Set \(b_2=2b_1-b_0-a\). In role \(j\) map \(x\) to the least nonnegative representative of \(ax+b_j\), and keep it only when that representative is in \(I=[0,(p-1)/2]\). These three retained lists are \(X,Y,Z\). All three are ordinary caps. Inside any role a modular midpoint would pull back to an integer midpoint in \(A\), by the choice of \(p\).

For an ordered original unit row \(x+z-2y=1\), its three images satisfy \(u+s=2v\bmod p\). The two high endpoint representatives are independent uniform field elements since, conditional on \(a\), the pair \((b_0,b_2)\) is uniform. If both endpoints belong to \(I\) and have the same parity then \(v=(u+s)/2\) as ordinary integers and all three are retained. This event has probability at least \(1/8\): the sum of the squares of the even and odd counts in \(I\) is at least \(|I|^2/2\). Conversely, whenever three transversal images are retained, a modular zero residual is an ordinary equality and it forces the original unit row: the original residual minus one has absolute value less than \(p\).

In each role the uncropped images are sampled without replacement at the one- and two-site level, as follows from affine two-transitivity. Its retained size has mean \(m|I|/p\) and variance at most \(m\). The probability that any role falls outside the asserted size range is \(o(1)\).

To place the lists back in the integers, take \(256X,\ 256Y+4,\ 256Z+9\). Modulo 256 a zero midpoint residual among the three tags forces all tags equal, and a \(+1\) residual forces endpoint tags 0 and 9 and middle tag 4. This proves the cap and the exact rounded-count identity.

### One common multiplier screens all false relations

**PROVED ON PAPER.** For a nonconstant same-role triple let \(d=x+z-2y\) in the source. For a non-unit transversal triple let \(d=x+z-2y-1\). Then \(d\ne0\bmod p\) in both cases. The signed residual \(D=u+s-2v\) of its uncropped representatives reduces to \(ad\bmod p\). For fixed \(d\) this is uniform among the nonzero field elements. All possible actual residuals are covered by \(D=r+hp\), where \(r\in[1,p)\) represents \(ad\) and \(h=-2,-1,0,1\).

Use the low \(k\) digits of \(D\bmod 16^k\), including when \(D<0\). For fixed \(h\), their law is bounded pointwise by \(16^k/(p-1)\) times the uniform law on all base-16 words, since \(r\mapsto(r+hp)\bmod 16^k\) is injective. Under that uniform law the number of digits in \(\{3,4,\ldots,12\}\) is binomial with parameters \(k,5/8\). Hoeffding's inequality bounds the probability of fewer than \((5/8-\epsilon)k\) by \(\exp(-2\epsilon^2 k)\). A union bound over the four shifts and all at most \(4m^3\) source triples costs \(o(1)\) for sufficiently large fixed \(C_\epsilon\).

To see why each such digit forces rejection, the carry into position \(i\) in the signed expression \(u+s-2v\) is the floor of its lower-digit residual divided by \(16^i\), hence belongs to \(\{-2,-1,0,1\}\). If \(D_i\) lies between 3 and 12, subtracting the carry leaves a residue between 2 and 14. When \(D=0\), on the other hand, the lower-digit residual is a multiple of \(16^i\) strictly between \(-2\cdot16^i\) and \(2\cdot16^i\). Its carry is \(-1,0\) or \(1\), and every digit passes.

The same construction can ensure a stronger separation in magnitude. For any fixed integer \(1\le b\le5\), call a position strongly rejecting if the cyclic distance of its local residue from zero exceeds \(b\). A residual digit in \(\{b+2,\ldots,16-b-3\}\) forces this, by the same carry calculation, and that interval has \(16-2b-4\) members. The union bound works for all five thresholds at once. In particular every false triple can be forced to have local error greater than three on at least \((3/8-\epsilon)k\) digits. Genuine triples have local error at most one at every digit.

For site separation, each same-role pair before cropping is uniform on ordered distinct field elements. Each pair from distinct roles is uniform independent, even for the same source site, since the corresponding pair of intercepts has invertible coefficient matrix modulo the odd prime. These laws are bounded by an absolute constant times a pair of independent uniform base-16 words. Their Hamming distance in the latter model is binomial with parameters \(k,15/16\). A second union bound handles all site pairs simultaneously.

The exceptional probability for size, distance, and the false-row tests together is \(o(1)\). The expected number of surviving designated ordered rows on the good event is at least \((1/8-o(1))2W(A)\), since the count off that event is at most \(2W(A)\). In particular a good choice retains at least \(W(A)/8\) distinct tagged endpoint pairs for all large \(m\). Combining the preliminary factor 32 proves \(w/256\).

### Four alternating edges can be ruled out one digit at a time

**PROVED ON PAPER.** Join \(u\in X\) to \(s\in Z\) when a transversal row passes everywhere, and color the edge by its middle \(v\in Y\). The color is unique and the coloring is proper. Even if one forgets the integer representatives, the strengthened digit promises above rule out a path or cycle of four edges in two alternating colors.

Write the four proposed rows as \((u_0,v,s_0),(u_1,v',s_0),(u_1,v,s_1),(u_2,v',s_1)\) with \(v\ne v'\). Properness forces \(u_0\ne u_1\). At a single digit let \(e_1,\ldots,e_4\) be the four local residues, taken modulo 16. Then
\[
               e_1-e_2-e_3+e_4 = u_{0,i}+u_{2,i}-2u_{1,i}\pmod{16}.
\]
When the four rows all pass this digit, the right side has cyclic distance at most four from zero. On the other hand the internal triple \((u_0,u_1,u_2)\) has local distance greater than four on at least \((1/4-\epsilon)k\) digits. This applies when \(u_0=u_2\) too. Thus at each of those positions at least one of the four candidate rows fails. For a path starting on the other side interchange the endpoint roles.

The graph property is called a *star edge coloring*. Its connection with progression-free integer sets predates this calculation. The digit proof also counts how often at least one of the four tests must reject when a putative configuration is presented. A bound strong enough for Erdős 142 would need more than the exclusion of this one pattern. [Dvořák, Mohar and Šámal](https://arxiv.org/abs/1011.3376)

### A six-edge obstruction missed by all three star colorings

**PROVED ON PAPER.** Take the six endpoint edges in cyclic order \((u_0,s_0),(u_1,s_0),(u_1,s_1),(u_2,s_1),(u_2,s_2),(u_0,s_2)\). Assign them three distinct middle labels in order \(a,b,c,a,c,b\). Regard each of the three roles in turn as the color of an edge between the other two. All three graphs are properly star edge colored. Nevertheless the six triples cannot all be ordinary rows. The alternating sum of their residuals cancels both endpoint sets and gives \(4(b-c)\), which is nonzero for distinct integer labels.

The randomly chosen words in the reduction can also make the low two bits of any two distinct sites differ by 2 modulo 4 on at least \((1/4-\epsilon)k\) positions: apply the pair concentration argument to this event of probability \(1/4\) for independent hexadecimal digits. At any such position for \(b,c\), the six residuals have alternating sum 8 modulo 16. Six residues with cyclic distances at most one cannot have this sum. Hence a positive fraction of positions already reject at least one of these six candidate rows. [Exact check of each colored projection and all 729 local error assignments](../work/phase41_six_rows.py) · [Output](../work/phase41_six_rows.log)

### Verification

**LEAN-CHECKED.** Lean verifies the two base-16 carry implications and both modulo-256 tag classifications. These are the local arithmetic statements. The probabilistic reduction above is proved on paper. [Lean source](MidpointDigitSeparation.lean) · [Axiom reports](../work/phase41_digit_lean.log)

**COMPUTED.** A reproducible finite example has 18 encoded sites, seven genuine rounded pairs, and 193 other transversal triples. All seven pass every digit. Each of the other triples is rejected at least 96 times out of 131 positions. Across all 744 nonconstant triples internal to the three lists, the minimum rejection count is 94. The minimum Hamming distance between distinct sites is 115. The implementation enumerates the actual integer midpoint pairs separately. [Exact checker](../work/phase41_midpoint_code.py) · [Output](../work/phase41_midpoint_code.log)
