# A one-step almost period of the raw difference count of a near-extremal cap

**PROVED ON PAPER.** Given any fixed \(K>0\), for every sufficiently large prime \(P\) there is a set \(A\subset\mathbb Z/P\) with no nonconstant three-term progression. Write \(C(t)=|A\cap(A+t)|\), \(L=\log(2P/|A|)\), and \(\Delta C(t)=C(t+1)-C(t)\). With one absolute constant \(c>0\), the **same set** satisfies
\[
 C(1)=|A|/2,\quad
 0\le\log\frac{r_3(P)}{|A|}=O_K(\log\log P),\quad
 \sup_{2\le r\le cL}\frac{\|\Delta C\|_r}{\|C-\mathbb EC\|_r}
 \le(\log P)^{-K}.
\]
Here \(r_3(P)\) is the ordinary integer extremum. The logarithms of inverse density of \(A\) and an integer maximum set have ratio tending to one. The same conclusion for the error, with the choice of parameters below, holds for the fixed five-site smoothing with weights \((1,2,3,2,1)/9\). Every occupied pair at distance one belongs to a disjoint pair. Thus even the largest allowed raw overlap at this step and a very small relative change of the centered profile can coexist with no occupied midpoint at that step.

## The construction and the noise estimate

**PROVED ON PAPER.** For a positive integer \(b\ge2\) take \(B=4b+4\), \(M=\lfloor P/(10B)\rfloor\). Choose any integer progression-free \(S\subset[0,M)\) with \(H=|S|\ge2\). Independently choose each \(U_i\) uniformly on \(\{0,\ldots,b-1\}\), and put
\[
 A=\bigcup_{i\in S}\{Bi+U_i,\ Bi+U_i+1\}.
\]
All points lie in \([0,BM)\); hence a modular midpoint equation is an integer equality. Its lower-coordinate discrepancy has absolute value at most \(2b<B\), forcing an exact midpoint equation in \(S\). Its three block indices then coincide, and each individual pair is progression-free. The interblock gaps also imply \(|A|=2H\) and \(C(1)=H\).

In the following norm calculations use counting measure; both ratios are invariant under converting to probability norms. For a nonzero signed displacement \(h\) set \(c_h=|S\cap(S+h)|\). All ordered pairs \((i,j)\) with \(i-j=h\) form a matching. Sharing a vertex would give three indices in arithmetic progression. Their differences \(U_i-U_j\) are therefore independent in this band. Let \(\nu(-1),\nu(0),\nu(1)=1,2,1\), let \(t_b(u)=(b-|u|)_+/b^2\), and put \(\psi=t_b*\nu\), using ordinary counting convolution. The expected profile of the nonzero bands is
\[
 m(t)=\sum_{h\ne0}c_h\psi(t-Bh).
\]
Bands have disjoint supports even after a one-site translation. Within each band the sum of the variances of the individual site counts is \(c_h(\|\nu\|_2^2-\|\psi\|_2^2)\le6c_h\), by the matching property. The same-block contribution \(H\nu\) has squared norm \(6H^2\) and is disjoint from these bands. Thus some single realization satisfies \(\|C-m\|_2\le\sqrt{12}\,H\). Counting-norm monotonicity gives this same bound for every \(r\ge2\). Independence between different bands is unnecessary.

The mean profile has mass \(4H(H-1)\) on at most \(2M(2b+1)\) sites. Hölder gives \(\|m\|_r\ge4H(H-1)/(2M(2b+1))^{1-1/r}\). Further,
\[
 \|\Delta m\|_r/\|m\|_r=\|\Delta\psi\|_r/\|\psi\|_r\le3/b .
\]
Indeed \(\Delta t_b\) is supported on \(2b\) sites, each of magnitude \(b^{-2}\), whereas \(\psi\) has mass 4 on \(2b+1\) sites. Young's inequality supplies the numerator bound. Finally the support of \(C\) has fewer than \(P/4\) sites. Thus \(\|\mathbb E C\|_r\le(1/4)^{1-1/r}\|C\|_r\le\|C\|_r/2\), giving an explicit centering allowance. With \(e_r=\|C-m\|_r/\|m\|_r<1\), we obtain
\[
 \frac{\|\Delta C\|_r}{\|C-\mathbb EC\|_r}
 \le\frac{2(3/b+2e_r)}{1-e_r},\qquad
 e_r\ll\frac{P^{1-1/r}}{H}.
\]

## Comparison to an integer maximum

**PROVED ON PAPER.** Take \(b=\lceil(\log P)^{K+2}\rceil\) and \(H=r_3(M)\). Partition \([0,P)\) into intervals of length at most \(M\). This gives \(r_3(P)\le\lceil P/M\rceil H\), so the logarithmic loss above is at most \(\log O(b)\). Raghavan's upper bound gives \(\log(P/r_3(P))\gg(\log P/\log\log P)^{1/6}\), which dominates that loss. Behrend's lower bound implies \(L^2\le C_0\log P\) for one absolute \(C_0\) at all sufficiently large \(P\) for each fixed \(K\). If \(2\le r\le L/(3C_0)\), then \((\log P)/r\ge3L\). Consequently \(e_r\ll e^{-2L}\), smaller than any fixed inverse power of \(\log P\). At \(r=2\) the elementary ternary-digit lower bound \(H\gg M^{\log_3 2}\) is itself enough for this error estimate with a polynomially decaying bound in \(P\). [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1) · [Elkin's strengthened Behrend bound](https://www.cs.bgu.ac.il/~elkinm/progfree.pdf)

For the fixed probability kernel \(W=(1,2,3,2,1)/9\), translation invariance and telescoping give \(\|W*C-C\|_r\le(8/9)\|\Delta C\|_r\) and \(\|\Delta(W*C)\|_r\le\|\Delta C\|_r\). Thus a raw centered error \(e\) yields a smoothed centered error at most \(e/(1-8e/9)\); the two spare powers in \(b\) absorb this factor. Uniform raw \(L^\infty\) almost periodicity fails: the jump from \(C(0)=2H\) to \(C(1)=H\) alone is half the peak. This result concerns an inference about one designated shift; it does not change the extremal upper bound.

**COMPUTED.** A seeded finite instance modulo 9,566,111 has 2,048 points, exactly 1,024 pairs at step one and no nonconstant modular progressions. Direct integer counts give centered squared errors \(984458049121/7480932208189\) before smoothing and \(404487602196290/7545756925928523\) after smoothing. A separate finite **existence** check uses all binary digits in 100 ternary places, \(b=1024\), and a prime above \(8BM\). Here \(\sum_{h\ne0}c_h^2=6^{100}-4^{100}\), since each ternary digit difference has multiplicity \(1,2,1\) and its signed-word representation is unique. The variance estimate gives \(e_2^2\le 12\cdot4^{100}(2b+1)/(16(6^{100}-4^{100}))<1/4096^2\); some choice therefore has raw centered relative error below \(4/585\). The explicit seeded instance and this existential bound are checked separately. [Exact checker](../work/phase23_jittered_cap.py) · [Transcript](../work/phase23_jittered_cap.log)
