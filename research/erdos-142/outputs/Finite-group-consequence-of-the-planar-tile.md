# Rounded planar blocks in finite abelian groups

**PROVED ON PAPER.** Let a planar torus tile have area \(\theta>0\) and height in \([0,B]\) with the squared-chord gain defined below. For each prime \(p\ge3\), set \(b_p=\lceil\theta p^2\rceil\). For every \(k\ge1\),
\[
r_3(\mathbb F_p^{\,2k})\ \ge\
b_p^k\max\left\{\frac1{1+\lfloor 2Bp^2k\rfloor},
\frac{3}{4(1+\lfloor4Bp^2\sqrt{k}\rfloor)}\right\}.
\]
In particular the guaranteed asymptotic base per coordinate is \(\sqrt{b_p}\). This applies to each of the following fixed, Lean-verified areas:
\[
\theta_7=\frac{17164320660371}{58500000000000},\qquad
\theta_8=\frac{6937277575883}{23625000000000}.
\]
The height bound \(B\) is fixed for each tile and may be large. The ceiling is taken in each two-coordinate block before passing to high dimension. [Seven-polygon tile](SevenTileArea.lean) · [Eight-polygon tile](EightPolygonIntegerBound.lean)

**PROVED ON PAPER, attribution.** Hunter's Theorem 2 (p. 10, v3) already gives the rounded factor \(\lceil(7/24)p^2\rceil^{n/2}\), with a prefactor of order \(n^{-2}\) for each fixed odd prime. Elsholtz, Hunter, Proske and Sauermann's Theorem 1.3 (p. 3, v1) already treats products of arbitrary cyclic groups of orders \(2\le m_i\le M\), with lower bound \(|G|(7/24)^{n/2}/(10^6M^2n^3)\). They explicitly identify larger planar tiles as a way to improve this constant. The argument below combines the independently rounded block sizes with concentration of the sampled block heights. Earlier notes here give the concentration bound without individual ceilings. [Hunter, Theorem 2](https://arxiv.org/pdf/2401.16106v3#page=10) · [EHPS, Theorem 1.3](https://arxiv.org/pdf/2406.12290v1#page=3) · [Earlier finite-group transfer](Finite-group-transfer-and-density-limit.md)

## Mixed orders and blockwise translation

**PROVED ON PAPER.** Consider \(G=\prod_{j=1}^k(\mathbb Z/u_j\mathbb Z\times\mathbb Z/v_j\mathbb Z)\) with \(u_j,v_j\ge2\). In block \(j\) choose a measurable planar tile \(T_j\subset[0,1)^2\) of area \(\theta_j>0\) and a height \(h_j:T_j\to[0,B_j]\) satisfying
\[
h_j(x)+h_j(z)-2h_j(y)\ \ge\ \|x-z\|_2^2
\quad\text{for }x+z=2y\bmod 1.
\]
The distance uses the ordinary representatives in the unit square. Write
\[
A=\prod_j\lceil\theta_j u_jv_j\rceil,\quad
M_j=\max(u_j,v_j),\quad C_j=B_j M_j^2.
\]
Then
\[
r_3(G)\ \ge\
A\max\left\{\frac1{1+\lfloor2\sum_j C_j\rfloor},
\frac3{4(1+\lfloor4\sqrt{\sum_j C_j^2}\rfloor)}\right\}.
\]
Any coordinate pairing is allowed. For an odd number of cyclic factors, the last order \(m\) can be treated as a single block on \((0,1/2)\), with height \(2x^2\), count factor \(\lceil m/2\rceil\) and \(C=m^2/2\). Its modular midpoint rows are ordinary, and its height gain is \((x-z)^2\).

In one block, translate the rectangular grid with spacings \(1/u_j,1/v_j\) uniformly around the torus. The expected number of points inside \(T_j\) is \(\theta_j u_jv_j\), by translation invariance. Some translate therefore has at least its ceiling. Fix one such translate independently in every block, and call its surviving index set \(D_j\). Translations cancel in all modular midpoint equations.

Choose a point uniformly in \(\prod_j D_j\). The sum \(S=\sum_j M_j^2h_j\) ranges in \([0,\sum_j C_j]\). If two endpoints in a block differ, their ordinary representatives differ by at least \(1/M_j\) in one coordinate. Thus every midpoint row with different endpoints has total height gain at least one. Within a single half-open \(S\)-interval of width \(1/2\), the total gain is strictly below one. The indices in any such interval are progression-free.

The full range uses at most \(1+\lfloor2\sum_j C_j\rfloor\) intervals. For the second estimate, independence and the bounded individual ranges give \(\operatorname{Var}(S)\le\sum_j C_j^2/4\). At least \(3/4\) of the mass lies within \(\sqrt{\sum_j C_j^2}\) of the mean by Chebyshev's inequality (a constant sum is immediate). Cover this central interval, including both ends, by at most \(1+\lfloor4\sqrt{\sum_j C_j^2}\rfloor\) half-open intervals. Pigeonholing gives the two bounds.

The forbidden pattern has \(x+z=2y\) and \(x\ne z\), equivalently all three points are distinct. When a cyclic modulus is even, \(x=z\ne y\) can occur with an order-two difference. This pattern is allowed here, as in EHPS Theorem 1.3. At odd primes the endpoint convention is equivalent to forbidding every nonconstant row.

## Exactly when the rounded constants increase

**COMPUTED + PROVED ON PAPER.** For odd primes the seven-polygon ceiling exceeds Hunter's ceiling exactly when \(p\ge23\). The eight-polygon ceiling exceeds Hunter's exactly when \(p\ge19\). The eight-polygon ceiling exceeds the seven-polygon ceiling exactly at \(p=19,31\) and at every prime \(p\ge59\).

| \(p\) | \(\lceil 7p^2/24\rceil\) | \(\lceil\theta_7p^2\rceil\) | \(\lceil\theta_8p^2\rceil\) |
| ---: | ---: | ---: | ---: |
| 17 | 85 | 85 | 85 |
| 19 | 106 | 106 | 107 |
| 23 | 155 | 156 | 156 |
| 31 | 281 | 282 | 283 |
| 53 | 820 | 825 | 825 |
| 59 | 1,016 | 1,022 | 1,023 |
| 67 | 1,310 | 1,318 | 1,319 |

Every prime \(p\ge5\) satisfies \(p^2\equiv1\pmod{24}\). The next integer above \(7p^2/24\) is at distance \(17/24\), so the new ceiling is larger exactly when \((\theta-7/24)p^2>17/24\). For the seven/eight comparison, \(66^2(\theta_8-\theta_7)>1\); the remaining prime cases are enumerated with integer arithmetic. These are comparisons of specified rounded formulas. An exponential improvement over Hunter's displayed lower bound at a given prime does not determine the best available construction for that prime.

## An explicit 114-letter block in characteristic 19

**COMPUTED.** In \(\mathbb F_{19}^2\) retain the indices \((i,j)\in\{0,\ldots,18\}^2\) whose physical points
\[
\left(\frac{i+13/18}{19},\frac{j+2/18}{19}\right)
\]
belong to the eight-polygon tile. The eight pieces contain \(79,6,4,14,10,0,0,1\) grid points respectively, for \(114\) in total. The block contains 1,804 nonconstant midpoint rows when endpoint order is ignored. The checker gives an integer height \(h\in[0,559]\) with \(h(x)+h(z)\ge2h(y)+1\) on every one. Consequently, for all \(k\),
\[
r_3(\mathbb F_{19}^{\,2k})\ge
114^k\max\left\{\frac{1}{559k+1},
\frac{3}{4(1+\lfloor4\sqrt{k\,109549433/12996}\rfloor)}\right\}.
\]
Indeed the variance of this height for a uniform block letter is exactly \(109549433/12996\). An exact integer level of the product height suffices; the full range has \(559k+1\) levels. The variance estimate places at least \(3/4\) of the words within two standard deviations of the mean, giving the second bound. The grid alphabet provides the product words; the selected level is the progression-free set.

**COMPUTED.** For the specific three-piece EHPS tile in Definition 4.1, the maximum over every translate of the \(19\times19\) grid and every positive \(\epsilon\) is exactly **113**. The new 114-point example therefore beats the best translate of that particular published template at this prime. To verify the maximum, take the union of the published tiles over \(\epsilon>0\), keeping the authors' half-open coordinate intervals and closed upper sum bounds. The two lower bounds involving \(+\epsilon\) become strict. Any finite selection of points in the union belongs to a single tile for sufficiently small positive \(\epsilon\). In phase coordinates \((u,v)\in[0,1)^2\), membership of a grid point can change only on a line \(a u+b v=19c\bmod 1\), from the six distinct supporting conditions \(x=1/2,\ y=1/2,\ x+y=2/3,\ 7/6,\ 17/12,\ 2x+y=3/2\), or at a phase seam. Splitting the phase square by these lines gives 23 open two-dimensional chambers. The verifier tests an interior point, every edge midpoint and every vertex, identifying opposite edges by the corresponding grid-index permutation. Across all 88 test phases it finds 113 at \((u,v)=(11/12,0)\) and none larger. [EHPS Definition 4.1, p. 9](https://arxiv.org/pdf/2406.12290v1#page=9)

**PROVED ON PAPER + COMPUTED.** The cap \(559\) is minimal for this specified alphabet and unit integer gain. The verifier first removes exposed points in layers to produce a feasible integral height. For the exact cap it starts from zero and repeatedly tightens each \(u(y)\) to at most \(\lfloor(u(x)+u(z)-1)/2\rfloor\). Every feasible integral height normalized to have maximum zero stays pointwise below every iterate. The initial certificate, shifted down, bounds the decreasing iterates from below, so the iteration terminates. Its fixed point is feasible, with maximum zero and minimum \(-559\); any feasible height with maximum zero therefore has minimum at most \(-559\). This local optimality concerns the height on these 114 specified points. No optimality is asserted for the alphabet or for \(\mathbb F_{19}^n\).

Run `python work/phase15_finite_group_transfer.py` from the research directory. It checks the prime thresholds, the physical grid membership, all modular rows and the exact variance using Python's standard library. The finite-group transfer and this discrete certificate are separate from the Lean proofs of the input tile areas and chord inequalities. [Exact checker](../work/phase15_finite_group_transfer.py) · [Transcript](../work/phase15_finite_group_transfer.log)

**COMPUTED.** A second referee reads the published inequalities directly as integer comparisons. Every intersection of the lines where grid membership changes has horizontal phase in multiples of 1/24, since their nonvertical slopes are 0, −1 and −2 and their intercepts are multiples of 1/12. Sampling horizontal phases in steps of 1/48 therefore hits all boundary slices and intermediate intervals. On each such slice, vertical phases in steps of 1/96 hit every boundary and every gap. This second enumeration gives the same maximum of 113. It independently generates the 114-point block's rows from unordered pairs of endpoints and propagates height bounds simultaneously. At cap 558 a negative value is forced after 1265 rounds. At cap 559 it verifies a feasible fixed point and the same variance. [Second exact referee](../work/phase15_finite_group_cap_referee.py)
