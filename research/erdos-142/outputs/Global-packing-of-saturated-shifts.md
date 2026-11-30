# A global packing bound for nearly saturated differences

**PROVED ON PAPER.** Let $A$ be a nonempty three-term-progression-free subset of $[0,N)$, $n=|A|$, and choose $s$ distinct positive differences $d_1,\ldots,d_s$. Write $C_i=|A\cap(A+d_i)|$, $D=\sum_i(1-2C_i/n)$, and $S=\sum_i d_i$. Then
\[
 (1-2^{s-1}sD)n(3/2)^s\le N+S. \tag{1}
\]
If $2^{s-1}sD<1$, a complete cube is present, so $S<N$. In particular, $s$ exactly saturated shifts at density $\alpha$ satisfy $s\le\log(2/\alpha)/\log(3/2)$. The interval estimate is sharp for all $s$ with $D=0$. The differences need no independence hypothesis. This gives an upper bound conditional on observed shifts. An unconditional integer bound would need to produce appropriate shifts.

The proof distinguishes a cube of addresses from the integers they represent. Write $q(u)=\sum u_i d_i$. The existing single-cube theorem bounds the fraction of occupied addresses in **one** translate. The estimate here counts simultaneous ternary expansions of **all** complete components of $A$. A second estimate below gives a global approximation without the factor $2^s$. [Previous transport and coding lemmas](Near-perfect-shifts-and-cube-stability.md)

## Disjoint expansion of all full cubes

**PROVED ON PAPER.** Any full binary cube $t+q(\{0,1\}^s)$ in $A$ has distinct addresses. Otherwise two disjoint subsets of the positive $d_i$ have the same positive sum $u$, and $t,t+u,t+2u$ form a progression. Each vertex is already matched to its bit flip in every chosen direction. No other neighbor at that distance is possible, so the full cube is a connected component of the union of the matchings. Distinct such components are disjoint.

For each full-cube center $t$, expand its binary addresses to ternary addresses $u\in\{0,1,2\}^s$. All integers $t+q(u)$ across **all** components and all addresses are distinct. If $t+q(u)=t'+q(v)$, choose bits $a_i,b_i,c_i$ with $2b_i-a_i-c_i=u_i-v_i$. Every value in $[-2,2]\cap\mathbb Z$ is possible. Now $t+q(a),t+q(b),t'+q(c)$ is a progression. For $t\ne t'$ the disjoint components make it nonconstant. If $t=t'$ and $u\ne v$, at least one coordinate of the three binary addresses differs, and binary injectivity again makes it nonconstant. The single-center ternary injectivity argument also appears in Korsky's Proposition 4.1. [Korsky, Arithmetic Progression-Free Subset-Sum Sets](https://arxiv.org/html/2606.24139v1#S4)

Every full center belongs to $[0,N-1-S]$. Thus the expanded sets are disjoint subsets of $[0,N-1+S]$. For $s$ ternary-place differences $1,3,\ldots,3^{s-1}$ and $A=q(\{0,1\}^s)$ with the shortest containing interval, the expansion occupies that entire interval of $N+S=3^s$ sites.

**LEAN-CHECKED.** Given a disjoint, injectively labelled family of full binary cubes in a set satisfying mathlib's integer \(\mathrm{ThreeAPFree}\), the Lean kernel proves injectivity of the entire ternary family, with no separation assumption on its generators. For nonnegative integer generators and \(A\subset[0,N)\), it proves \((\#\mathrm{centers})\,3^s\le N+\sum d_i\). The passage from nearly saturated matches to full components is the paper argument below. [Lean certificate](SaturatedCubePacking.lean) · [Lean 4.33.1 log](../work/phase24_saturated_cube_lean.log)

The earlier transport estimate proves that for a uniform root $x\in A$ and a uniform binary address, the probability its signed walk fails is at most $sD/2$. The pointwise walk estimate does not use address injectivity. The expected number of failed addresses per root is at most $2^{s-1}sD$. Thus the fraction of roots for which every address succeeds is at least $1-2^{s-1}sD$. For any such root the cube, with initially signed increments, is a translate of the unsigned full cube. Counting its component once for each of its $2^s$ vertices proves (1).

## A polynomial-error approximation of the entire occupied set

**PROVED ON PAPER.** Give $x\in A$ the address $b(x)$ whose $i$-th bit is $1$ if $x-d_i\in A$ and $0$ otherwise. Give $x$ the integer center $t(x)=x-q(b(x))$, and put $F_t=\{b(x):t(x)=t\}$. Within each fibre a recorded address yields one point, and recorded sites from different fibres are disjoint. There is no requirement that all possible binary addresses have distinct integer images. If $\partial F$ denotes the undirected edge boundary in the ordinary binary cube, then
\[
 \sum_t |\partial F_t|\le (2s-1)nD. \tag{2}
\]
Indeed each boundary incidence from an occupied address in direction $i$ has either a missing $i$-match or a change in some other bit $j$ on the $i$-edge. A completely commuting square changes only the bit of the traversed edge. For a fixed pair $i,j$ the remaining components are alternating paths on at most four vertices, as proved in the transport lemma. Each such component has precisely two missing color incidences. On a path of at most two edges, at most two edges can change another bit. On a three-edge path of colors $i,j,i$, the outside vertices have $j$-bit zero, while the two ends of the middle edge have opposite $j$-bits. Thus only one of the two outside edges changes the other bit. The middle edge accounts for at most one more. Counting the two ends of each offending edge charges at most four bad incidences per path, or twice its number of missing incidences. Summing unordered pairs gives at most $2(s-1)nD$ such incidences. Missing own-color matches cost at most $nD$ more.

Round each $F_t$ to the whole binary cube if $|F_t|>2^{s-1}$ and to the empty cube otherwise. The total number of additions and removals **counted with multiplicity of addresses** is at most $(2s-1)nD$. Indeed $\min(|F|,2^s-|F|)\le|\partial F|$. For a short proof, choose independent uniform cube vertices, and replace the first vertex's bits in order by the second's bits. The expected number of steps crossing the two sides equals $|\partial F|/2^s$. It dominates the probability $2p(1-p)$ that the endpoints belong to opposite sides, which is at least $\min(p,1-p)$, with $p=|F|/2^s$. Summing and pushing addresses to their integer images proves the same $\ell^1$ bound for $1_A$ versus the sum of the rounded cube counting functions. The latter counts all addresses, including overlaps.

The same random-path calculation gives the sharper site-weighted estimate
\[
 \frac{1}{n}\sum_t |F_t|\bigl(1-|F_t|/2^s\bigr)\le \frac{2s-1}{2}D .
\]
This controls the probability that a uniform address is missing from the canonical fibre of a uniform occupied root.

## Partial fibres and a global code bound

**PROVED ON PAPER.** Keep any collection of centers each missing at most $h<2^{s-1}$ binary addresses. For any fixed integer $z$ take all its ternary representations $z=t+q(u)$ from these centers. Distinct representations have different $u$. If two ternary words differ in $l$ coordinates, the bit construction above can be repeated in $2^{s-l}$ disjoint sets of addresses by choosing arbitrary common bits off their differing coordinates. Each triple must lose an address, since surviving integer sites in different canonical fibres are disjoint, and two distinct surviving addresses of one fibre also have distinct images. Consequently $2h\ge2^{s-l}$ in any collision. For $2h<2^{s-2r}$ the representations form a ternary code of minimum distance greater than $2r$. Disjoint Hamming balls of radius $r$ give
\[
 (\#\text{ retained centers})\,\sum_{j=0}^r {s\choose j}2^j \le N+2S.
\]
Each retained fibre contains two complementary binary addresses since its occupancy exceeds $1/2$. Their average $t+S/2$ belongs to $[0,N-1]$. Hence the union of its ternary images lies in an interval of length $N-1+2S$, giving the displayed bound after summation over $z$. Equation (2) also bounds the fraction of sites in nearly-full fibres. For a fixed missing-fraction cutoff $0<\epsilon<1/2$, the mass in fibres with more than $\epsilon2^s$ holes is at most $(2s-1)nD/\epsilon$, by $|\partial F|\ge\min(|F|,2^s-|F|)$. The old code estimate used a single center; the factor counting retained centers here is essential.

**COMPUTED.** A standard-library verifier exhausts the 442 nonempty caps of the 11-site interval, testing 13,290 collections of one through three observed positive differences. It checks the total canonical boundary, the rounding error, the full-cube packing and the cross-center collision inequality for every observed hole cutoff. It separately checks equality in the interval estimate through six ternary digits. [Exact verifier](../work/phase24_saturated_shift_packing.py) · [Output](../work/phase24_saturated_shift_packing.log)
## Simultaneously smooth saturated shifts close to the true integer extremum

**PROVED ON PAPER.** Write $L_*=\log(2P/r_3(P))$ for primes $P$ increasing to infinity. For any fixed $K>0$ and any integer $s=s(P)\ge1$ with $s=o(L_*)$, there exist genuine progression-free sets $A\subset\mathbb Z/P$ whose chosen differences $1,3,\ldots,3^{s-1}$ are all saturated. They satisfy
\[
 \log(r_3(P)/|A|)\le s\log(3/2)+O_K(\log\log P),\qquad
 \sup_{\substack{1\le |u|\le(3^s-1)/2\\2\le r\le cL}}
 \frac{\|C(\cdot+u)-C\|_r}{\|C-\mathbb EC\|_r}\le(\log P)^{-K},
 \qquad L=\log(2P/|A|),
\]
for one absolute $c>0$ and all sufficiently large $P$ depending on the parameters. Here $r_3(P)$ is the integer extremum. The logarithmic inverse density has ratio tending to one to that of the true extremum. This supplies the joint example for growing $s$. The earlier construction treated one designated saturated shift. [One-shift jitter calculation](Almost-periods-of-near-extremal-progression-free-sets.md)

Let $Q$ have the $2^s$ binary ternary-place addresses, $q=(3^s-1)/2$, $b=\lceil3^s(\log P)^{K+2}\rceil$, $B=8b+8$, $M=\lfloor P/(10B)\rfloor$. Choose an integer cap $S\subset[0,M)$ of size $H=r_3(M)$, independent uniform integer jitters $U_i\in[0,b)$, and take the union of $Bi+U_i+Q$ over $i\in S$. The within-block digit discrepancy is less than $2(b+q)<B$, so any progression forces equal coarse indices. Each block is a cap, and all points lie below $P/10$, giving modular progression-freeness as well. All generator matches stay in a single block, and unique balanced ternary differences give exact saturation. Partitioning the $P$-interval into pieces of length $M$ proves the stated cardinality estimate.

Let $\nu$ be the difference profile of $Q$, with mass $4^s$ and $\|\nu\|_2^2=6^s$. Write $\psi=t_b*\nu$, where $t_b(u)=(b-|u|)_+/b^2$. Let $m$ be the sum of the mean profiles of the nonzero coarse differences. For each such difference, its coarse pairs are disjoint, giving independent translated copies of $\nu$ in that band. The bands are disjoint and the zero band is $H\nu$. The variance calculation therefore gives one realization satisfying $\|C-m\|_2\le\sqrt2 H6^{s/2}$. On the other hand $m$ has mass $4^s H(H-1)$, so $\|m\|_r\ge 4^s H(H-1)P^{-1+1/r}$ in counting norms. The disjoint bands and the triangular kernel give $\|m(\cdot+1)-m\|_r/\|m\|_r\le4/b$ by Young and Hölder, since $\psi$ is supported on at most $4b$ sites. Telescope to every $|u|\le q$.

For $r\ge2$, the relative noise is at most $O((\sqrt6/4)^sP^{1-1/r}/H)=O((\sqrt{3/2})^s e^L P^{-1/r})$. The integer lower and upper bounds imply $L^2=O(\log P)$ and $L\gg(\log P/\log\log P)^{1/6}$ because $s=o(L_*)$. Thus the noise is at most $O(e^{-2L})$ whenever $2\le r\le cL$ for a small absolute $c$. The profile $C$ has support of fewer than $P/4$ sites, so subtracting its mean leaves at least half its norm. These bounds give the simultaneous estimate. [Integer upper bound, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1) · [Behrend-scale lower bound](https://arxiv.org/abs/2406.12290)

**COMPUTED finite existence certificate.** Taking $s=6$, $t=120$ coarse ternary-place digits and $b=364\cdot2^{14}$ gives six saturated directions. For any prime above $16B3^t$, one choice of the jitters has centered $L^2$ ratio below $2/1365$ for every one of the 364 integral shifts across the fine cube. Disjoint coarse bands have $\sum_{h\ne0}c_h^2=6^t-4^t$. Hence the squared relative noise is at most $2\cdot4^t6^s(4b)/[(6^t-4^t)16^s]<1/4096^2$. The verifier checks this finite inequality with integers and combines it with $4q/b=1/4096$. The explicit certificate is a bound proving existence; it does not enumerate the resulting set.
