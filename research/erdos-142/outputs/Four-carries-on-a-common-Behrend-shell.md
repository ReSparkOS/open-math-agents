# Four carries on a sphere can span almost the entire Hamming cube

**PROVED ON PAPER.** For every radix \(q\ge33\) and \(11\le k\le 2q-25\), there are three words of length \(d=8+2k\) whose ordinary base-\(q\) integers form a proper three-term arithmetic progression. Each has exactly four digits at least \(q/2\), and all three have the **same digit sum and the same sum of squared digits**. There are just four nonzero carries. The three pairwise Hamming distances are \(d,d-2,d-2\). Thus a minimum-distance guarantee, even this close to maximal, cannot certify that sparse carries are harmless on a squared-distance shell.

**PROVED ON PAPER.** This behavior occurs in abundance on a large shell even after fixing the cubic digit moment as well. Take \(q\to\infty\), \(d=8+2k=\Theta(\log q)\), \(N=q^d\). For some common digit sum, squared sum and cubic sum, the set \(S\) of words with those values and exactly four upper-half digits has
\[
 |S|\ge N\exp[-O(\sqrt{\log N})],
 \qquad \#\{\text{proper integer 3APs in }S\}\ \ge |S|\,N^{1/2-o(1)}.
\]
Every progression counted in this lower bound has the distances and four carries above. On this shell the usual independent-sampling alteration guarantee \(p|S|-p^3\#\mathrm{3APs}\), optimized over the retention probability, is at most \(|S|N^{-1/4+o(1)}\). This is a limitation of that numerical guarantee. Other shells, nonuniform sampling, and deletions that destroy many progressions at once remain possible.

## Four exceptional blocks

Write the two-digit base-\(q\) expressions for the integers \(q-2,q-1,q\) as \(X_0=(0,q-2),\,Y_0=(0,q-1),\,Z_0=(1,0)\). Let \(v^*\) complement both digits by \(j\mapsto q-1-j\). Concatenate the progression, its reversal, its digitwise complement, and the reversed complement. These four two-digit blocks give prefixes
\[
 X=X_0 Z_0 X_0^* Z_0^*,\qquad
 Y=Y_0 Y_0 Y_0^* Y_0^*,\qquad
 Z=Z_0 X_0 Z_0^* X_0^*.
\]
Each two-digit block is an ordinary integer progression in one order or the other, so concatenation remains a progression. Each block has one nonzero carry and two positions at which the digitwise midpoint identity fails. The three prefixes have the same digit sum, exactly four upper-half digits each, and each endpoint's sum of squares is below the middle's by \(4q-8\). The endpoint prefixes differ in all eight positions. Each endpoint and the middle agree at two positions.

Choose positive integers \(t_1,\ldots,t_k\) with \(\sum t_i^2=2q-4\). Append the \(k\) digit triples \((0,t_i,2t_i)\), then their \(k\) reversals. They introduce no carries. Each endpoint's digit sum equals the middle's, and its squared excess across the appended coordinates is \(2\sum t_i^2=4q-8\), exactly compensating the prefix. Every \(2t_i<q/2\) because \(t_i\le\sqrt{2q-4}\) and \(q>32\). All three digits differ in every appended coordinate. A Hamming ball containing all three words would have radius at least \(\lceil(2d-4)/3\rceil\): the sum of the three distances to any center is at least two per all-distinct position and at least one at each remaining position.

To obtain exactly \(k\) positive roots, start with \(k-4\) ones. Replace \(j\) of these with twos, choosing \(0\le j\le7\) so that \(R=2q-k-3j\equiv4\bmod 8\). The hypotheses give \(k-4\ge7\) and \(R\ge4\). By the four-square theorem write the odd integer \(R/4=a^2+b^2+c^2+d_0^2\). The four integers \(a+b+c+d_0,\ a-b+c-d_0,\ a+b-c-d_0,\ a-b-c+d_0\) are odd and have squared sum \(R\). Their absolute values complete the tuple. [Four-square theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumFourSquares.html#Nat.sum_four_squares)

**LEAN-CHECKED.** The prefix identities and four-square change of variables have symbolic Lean proofs. The complete \(q=41,d=30\) example, including the ordinary integer equality, both exact sums, digit range and large-digit count, has a kernel certificate. Its common digit sum is 208 and its common squared sum is 6556. The Python checker independently verifies every stated \(q,k\) in \(33\le q\le101\), a total of 6,831 cases, including the number of actual carry boundaries. [Lean proof](SparseCarryShellPacket.lean) · [Lean transcript](../work/phase31_defect_kernel_lean.log) · [Radix checker](../work/phase31_defect_packets.py) · [Output](../work/phase31_defect_packets.log)

## Imposing a cubic moment as well

**PROVED ON PAPER.** For every \(q\ge4096\) and \(43\le k\le q\), the same four carries and distances \(d,d-2,d-2\) are possible while preserving all three digit moments of degrees \(1,2,3\). As before, each word has precisely four digits in the upper half.

Put \(v=\lfloor q/2\rfloor+2\). In the original prefixes subtract \(q-1-v\) from entries five and seven of all three words (positions numbered from one). This common change preserves the ordinary progression and every carry. The altered endpoint prefixes still have the middle's digit sum. Each endpoint's second and third moments are now smaller than the middle's by \(2R\) and \(6W\), respectively, where
\[
 R=q+v-3,\qquad W=\big((q-1)(q-2)+v(v-1)\big)/2 .
\]
Append \(k\) triples \((b_i-t_i,b_i,b_i+t_i)\) followed by their reversals. Per pair, each endpoint gains \(2t_i^2\) in its second moment and \(6b_it_i^2\) in its third relative to the middle. Thus it suffices to arrange \(\sum t_i^2=R\) and \(\sum b_it_i^2=W\).

Start with \(k-4\) ones. Raise at most seven to twos so that the leftover square sum is \(4\bmod8\), and complete with four positive odd roots as above. The leftover is at least \(R-k+4-21\ge q/2-19>0\). At least \(k-11\ge32\) unit steps remain. For the centers, set \(b_0=\lfloor W/R\rfloor\). Substitution of \(v=\lfloor q/2\rfloor+2\), separately for even and odd \(q\), gives \(2q/5<W/R<7q/16\). With all \(b_i=b_0\), the missing amount is the integer \(W-b_0R\in[0,R)\). At any unit step increase \(b_i\) by any integer from zero to \(\lfloor q/16\rfloor-2\). The available increments fill an integer interval of length at least \(32(\lfloor q/16\rfloor-2)\ge 2q-96>R\), so the third moment can be matched exactly. At unchanged centers \(t_i\le\sqrt{R}<q/32\), and changed centers have \(t_i=1\). All appended digits stay in the lower half.

**LEAN-CHECKED.** The kernel verifies the symbolic modified prefix identities and one full \(q=4096,\ d=94\) progression. Its common digit moments are \(164470,\ 312247762,\ 636607054558\). **COMPUTED.** An independent radix checker verifies 160 choices of \(q,k\), including every carry, all digits and all three pairwise distances. [Lean statements](SparseCarryShellPacket.lean) · [Compiler transcript](../work/phase31_defect_kernel_lean.log) · [Cubic checker](../work/phase31_defect_cubic.py) · [Checker output](../work/phase31_defect_cubic.log)

## Counting progressions on one large shell

For sufficiently large \(q\), set \(B=\lfloor\sqrt{q/k}\rfloor,\ U=\lceil\sqrt{2q}\rceil,\ J=[U,\lfloor(q-1)/2\rfloor-U]\cap\mathbb Z\) and \(\ell=|J|\). Choose the first \(k-11\) entries of \(t\) arbitrarily from \([1,B]\). Reserve seven entries initially equal to one and four slots for the odd-square completion. There is sufficient remainder because the first group contributes at most \(q\); the previously described adjustment of seven ones costs at most 21. Make one deterministic choice for the remaining four roots. This gives exactly \(F=B^{k-11}\) distinct vectors, all with squared sum \(2q-4\) and entries at most \(U\).

Choose independently a vector \(t\) of this kind and \(b\in J^k\). Classify a pair \((t,b)\) by the two integers \((\sum t_i,\sum t_i b_i)\). There are at most
\[
 P_1=(kU+1)(kU\lfloor q/2\rfloor+1)
\]
classes. Cauchy–Schwarz gives at least \(F^2\ell^{2k}/P_1\) ordered pairs \((t,b),(u,c)\) in the same class. Append to the eight prefix coordinates the following two groups of ordinary rows:
\[
 (b_i-t_i,b_i,b_i+t_i),\qquad(c_i+u_i,c_i,c_i-u_i).
\]
All entries lie in the lower half. Equality of the first signature cancels the change in the digit sum. The second cancels the cross terms in the sum of squares. Each endpoint's squared excess over the middle on the appended coordinates is \(\sum t_i^2+\sum u_i^2=4q-8\).

These are distinct proper progressions even when counted with unordered endpoints. Their fixed prefixes distinguish the two endpoint roles, and the suffix recovers \(b,c,t,u\). There are at most \(P_2=(dq+1)(dq^2+1)\) choices of common digit sum and squared sum. Some single shell thus contains at least \(F^2\ell^{2k}/(P_1P_2)\) such progressions. Each middle occurs in at most \(F^2\), since its digits specify the centers. Its shell has at least \(\ell^{2k}/(P_1P_2)\) sites.

Now \(\ell=q/2-O(\sqrt q)\), \(P_1P_2=(dq)^{O(1)}\), and \(2k=d-8\). The shell size estimate follows. Using \(|S|\le N\), the logarithm of the progression count divided by \(|S|\) is at least \((1/2-o(1))d\log q\). The optimized alteration guarantee follows by maximizing the cubic polynomial in \(p\) (its unconstrained maximum is \(2|S|\sqrt{|S|/(3\#\mathrm{3APs})}/3\)). [Exact finite lower estimates from the counting formula](../work/phase31_defect_count.py) · [Output](../work/phase31_defect_count.log)

### Many progressions after fixing all three moments

Take \(q\ge65536\) and \(43\le k\le q/200\). Set \(B=\lfloor\sqrt{q/(100k)}\rfloor\), \(J=[b_0-\lfloor q/100\rfloor,b_0+\lfloor q/100\rfloor]\cap\mathbb Z\). Choose the first \(k-43\) steps in \([1,B]\), and their centers arbitrarily in \(J\). Reserve 39 unit steps and four completion slots. The free steps contribute at most \(q/100\) to the square sum. As before, change up to seven reserved ones into twos, then complete the four slots with four positive odd roots. Their squared sum exceeds \(q\), so their largest root \(r\) satisfies \(r^2>q/4\). There are at least 32 reserved unit steps.

Start all reserved centers at \(b_0\). The signed error \(E=W-\sum b_it_i^2\) satisfies \(|E|\le R+q^2/10000\). Add \(\lfloor E/r^2\rfloor\) to the center of the largest root. The change has magnitude at most \(4R/q+4q/10000+1<q/100\), while the remaining error is in \([0,r^2)\). Correct it exactly by the same unit-center adjustments as above. The freely chosen centers and largest-root center are within \(q/100\) of \(b_0\), and \(t_i\le\sqrt{2q}<q/32\), so all digits remain strictly below \(q/2\). This yields \(F=B^{k-43}\) choices of full step vector and \(L=|J|^{k-43}\) center vectors per step vector. The chosen coordinates recover the input uniquely; the full steps depend only on the free steps.

Match two such tuples by equality of the three entries
\[
 \Big(\sum_i t_i,\ \sum_i b_it_i,\ \sum_i(3b_i^2t_i+t_i^3)\Big).
\]
With the shifted eight-coordinate prefixes, use the first tuple for forward rows and the second for reversed rows. Each tuple has \(\sum t_i^2=R\) and \(\sum b_it_i^2=W\). The common signatures cancel the signed terms in each power expansion. The remaining endpoint excesses are \(2R\) and \(6W\), exactly offsetting the prefix. The three integer signature entries admit \((dq)^{O(1)}\) possible values, as do the three common moments. By Cauchy–Schwarz followed by pigeonholing, some three-moment shell has at least \(F^2 L^2/(dq)^{O(1)}\) distinct proper progressions. Each middle occurs in at most \(F^2\) of them. For \(k=\Theta(\log q)\), \(\log L=(k-43)(\log q-O(1))\) and \(\log F=(k-43)(\tfrac12\log q-O(\log k))\). These imply both headline inequalities for this three-moment shell.

**COMPUTED.** At \(q=65536,\ k=45\), a replay of 81 chosen step/center tuples gives 219 distinct integer progressions on 35 common three-moment shells. For 120 of these progressions the two step vectors differ. At \(q=2^{10000}\), \(d=10008\), conservative integer rounding in the general counting formula gives \(\log(\#\text{3APs}/|S|)/\log N\ge 0.483276\). [Exact construction and count](../work/phase31_defect_cubic_count.py) · [Output](../work/phase31_defect_cubic_count.log)

## A uniform limitation for sparse marked symbols on any ellipsoid

**PROVED ON PAPER.** Consider a common radix \(q\ge3\) and length \(d\ge2\), with \(N=q^d\). At each position take any safe alphabet of size at most \(\lfloor q/2\rfloor+1\); this includes the scalar cyclic alphabets admitting a chord-increasing height. Consider words on one level of any real positive-definite quadratic polynomial in all \(d\) digits, allowing cross terms and an arbitrary center. If every retained word has at most \(t=o(d)\) positions outside its safe alphabet, then, as \(N\to\infty\),
\[
 \log_2(N/|S|)\ \ge\ (2\sqrt2-o(1))\sqrt{\log_2 N}.
\]
The same conclusion holds for variable \(t\) if the retained words also have minimum Hamming distance at least \(t+1\). This assumption expresses a decoder that must distinguish any \(t\) known erasures. The bound concerns a footprint certified via per-symbol safe alphabets. A rule that directly recognizes sparse *row* defects without localizing them to marked symbols need not satisfy the alphabet-count hypothesis. [Circle bound on a scalar alphabet](Circle-and-planar-obstructions.md)

Indeed each fixed mask of exceptional positions is one digit box. Fix all but two coordinates. The uniform positive-definite conic estimate in the earlier mixed-radix result bounds the remaining number of solutions by \(q^{o(1)}\) as \(q\to\infty\), independently of coefficients. For \(t\le d/2\) the number of masks is at most \(2^{d H_2(t/d)}\), where \(H_2\) is binary entropy. For \(t=o(d)\), the masks and their at most \(t\) unconstrained digit alphabets cost \(2^{o(d)}\) relative to an all-safe footprint. Consequently
\[
 \log_2(N/|S|)\ \ge\ (2-o(1))\log_2q+(1-o(1))d-O(1)
\]
when \(q\to\infty\). The arithmetic–geometric mean inequality gives the displayed coefficient. For bounded \(q\) the safe alphabet fraction is at most \(3/4\), so the loss is already \(\Omega(d)\) after the same entropy allowance. Finally, puncturing any \(t\) coordinates is injective at minimum distance \(t+1\), hence the deficit is at least \(t\log_2 q\). Along any potentially competing sequence with deficit \(O(\sqrt{\log_2N})\) this forces \(t/d=o(1)\). The argument extends the half-alphabet sphere obstruction to unions over all sparse exception masks; it does not assume the words form a linear code. [Uniform two-coordinate conic estimate](Mixed-radix-ellipsoid-barrier.md)
