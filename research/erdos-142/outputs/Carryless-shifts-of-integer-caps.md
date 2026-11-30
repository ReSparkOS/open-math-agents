# Carryless ternary shifts of ordinary integer sets

Identify \([0,3^n)\cap\mathbb Z\) with its \(n\) ternary digits. Write \(A\oplus t\) for translation in \(\mathbb F_3^n\), read back as ordinary integers. A *cap* below means a set with no nonconstant ordinary three-term arithmetic progression. Let \(C_k\) denote the maximal size of a cap in the finite vector space \(\mathbb F_3^k\), using vector-space progressions.

**PROVED ON PAPER.** If \(A\) is a nonempty ordinary cap, the dimension of its carryless translation stabilizer is at most \(\lfloor n/2\rfloor\). This bound is attained for every \(n\). If \(A\) has density \(\alpha\) and the stabilizer has dimension \(d\), one also has \(\alpha\le C_d/3^d\).

**PROVED ON PAPER.** Let \(1\le k\le n\). For any \(A\), put

$$L_k=3^{-k}\big(|A|-3^{n-k}C_k\big).$$

If \(L_k>0\), the number of carryless translates containing fewer than \(L_k\) vertex-disjoint ordinary progressions is at most

$$\sum_{i=0}^{k-1}\binom ni2^{n-i}.$$

This counts translating vectors, including multiplicities when a stabilizer is present. The same exceptional *proportion* holds for distinct translated sets. Every translate has exactly the same difference multiset at every indexed carryless difference. This equality also holds on every projection to a subset of digit positions, including projections with multiplicities. Corresponding fibres over fixed outside coordinates differ by translation and a relabeling of the outside coordinates.

## Disjoint progressions at prescribed digit positions

**PROVED ON PAPER.** Fix any set \(J\) of \(k\) coordinates. Partition by the digits outside \(J\). In each fibre take a maximal collection of disjoint affine lines belonging to \(A\) in \(\mathbb F_3^J\). Removing their points leaves at most \(C_k\) sites in each fibre, so there are at least \((|A|-3^{n-k}C_k)/3\) disjoint lines altogether.

A line varying on \(h\ge1\) coordinates has three distinct digits on each of those coordinates and constant digits elsewhere. After uniform independent translations on \(J\), the probability that one specified site has digit \(1\) in all \(h\) varying coordinates is \(3^{-h}\). The three possible specifications are disjoint events, so the probability that the line forms a coordinatewise ordinary progression is \(3^{1-h}\). On success, its two other sites carry digits \(0\) and \(2\) at each varying coordinate. Summing the coordinate equalities with weights \(3^i\) gives an ordinary integer progression. Some common translation pattern on \(J\) therefore produces at least \(L_k\) disjoint ordinary progressions. Every extension to the remaining \(n-k\) coordinates preserves those progressions.

Consequently the exceptional translations do not realize all \(3^k\) patterns on any \(k\)-set of coordinates. For completeness let \(B_0,B_1,B_2\) be the sections of this exceptional family on the last coordinate, and set \(U=\bigcup B_i,\ I=\bigcap B_i\). Then \(\sum |B_i|\le2|U|+|I|\). The union cannot realize all patterns on \(k\) coordinates. The intersection cannot realize all patterns on \(k-1\), since the last coordinate would give a shattered \(k\)-set. This gives the recurrence \(S(n,k)\le2S(n-1,k)+S(n-1,k-1)\), with \(S(n,0)=0\) and \(S(n,k)=3^n\) for \(k>n\). Pascal's identity yields the stated bound. [Karpovsky–Milman coordinate density theorem](https://www.sciencedirect.com/science/article/pii/0012365X78901978)

For a uniform numerical version, the degree-count estimate in Ellenberg–Gijswijt gives \(C_k\le3(69/25)^k\). Indeed their Theorem 4 bounds \(C_k\) by three times the number of ternary monomials of total degree at most \(2k/3\); this number is at most \(((1+x+x^2)/x^{2/3})^k\) with \(x=3/5\), and \((1+x+x^2)^3<(69/25)^3x^2\). Take \(k=\lceil\log(6/\alpha)/\log(25/23)\rceil\) when this is at most \(n\). Then \(L_k\ge |A|/(2\cdot3^k)\). In particular when \(\alpha\ge\exp(-O(\sqrt n))\), all but a proportion \((2/3)^n\exp(O(\sqrt n\log n))\) of the translations contain at least \(\exp(-O(\sqrt n))|A|\) disjoint ordinary progressions, even if \(A\) itself is a cap. Thus a test using only translation-invariant carryless difference profiles across all digit scales cannot detect integer progression-freeness. [Ellenberg–Gijswijt, Theorem 4 and Corollary 5, pp. 341–342](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p08-p.pdf)

## The stabilizer bound and sharpness

**PROVED ON PAPER.** Let \(H\) be a \(d\)-dimensional space of carryless periods, and choose any \(d\) coordinates \(J\) such that projection \(H\to\mathbb F_3^J\) is invertible. Translating any \(a\in A\) by a suitable period gives \(x\in A\) whose digits on \(J\) are all \(1\). If a nonzero \(h\in H\) vanished outside \(J\), the distinct sites \(x\ominus h,x,x\oplus h\) would form an ordinary progression digit by digit. Thus the complementary projection \(H\to\mathbb F_3^{[n]\setminus J}\) is injective for every such \(J\), giving \(2d\le n\).

Every \(J\)-fibre of \(A\) has at most \(C_d\) points. Otherwise take a vector-space line inside it and choose a period whose values on \(J\) put one member at digit \(1\) on its varying coordinates. The translated line stays in \(A\) and becomes an ordinary progression. Summing over the fibres gives the density bound.

For sharpness take independent pairs of digits \((u,-u)\) in \(\mathbb F_3^2\), fixing the leftover digit to zero for odd \(n\). Each pair is an ordinary base-nine digit from \(D=\{0,5,7\}\). The set \(D\) has no nonconstant progression, and its residuals \(a+c-2b\) omit \(1\) and \(-1\). In a proposed nonconstant row, let \(j\) be the largest base-nine position where the three digits differ. Its residual has magnitude at least \(2\cdot9^j\). The lower positions contribute at most \(14(9^j-1)/8<2\cdot9^j\). Thus the entire product is an ordinary cap and, as a vector subspace, has stabilizer dimension \(\lfloor n/2\rfloor\).

These results impose necessary restrictions on individual caps and on arguments based on carryless statistics. The unrestricted asymptotic upper bound for \(r_3(N)\) remains open.

**COMPUTED.** The checker compares ordinary progression packings with the coordinatewise criterion and enumerates small stabilizers, translations, and shattering bounds. [Exact checker](../work/phase37_upper_ternary_shifts.py) · [Transcript](../work/phase37_upper_ternary_shifts.log)
