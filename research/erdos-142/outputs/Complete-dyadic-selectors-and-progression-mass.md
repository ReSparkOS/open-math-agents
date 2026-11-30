# Complete dyadic selectors suffice for the square-root upper-bound problem

**PROVED ON PAPER.** For a measurable \(S\) on the unit circle write \(\mu=|S|\), \(\Lambda(S)=\int 1_S(y-t)1_S(y)1_S(y+t)\,dy\,dt\) and \(R(S)=\Lambda(S)/\mu^3\). A *complete \(q\)-selector* chooses one member of almost every fibre of \(x\mapsto qx\bmod1\); its measure is exactly \(1/q\). The following statements are equivalent, with possibly different positive absolute constants.

1. \(r_3(N)\le C_0N\exp(-c\sqrt{\log N})\) for all \(N\ge2\).
2. For every power of two \(q\ge2\), every complete \(q\)-selector satisfies \(R(S)\ge\exp[-C(\log q)^2]\).
3. The bound in item 2 holds when \(S\) is a union of whole dyadic intervals of equal length.

All logarithms are natural. The extra constraint of a complete selector is significant for a search: at each stage of doubling the only decision over a retained point is a binary choice. The theorem is a reduction; none of the three statements has been proved here.

## Encoding a dense integer set in a complete selector

**PROVED ON PAPER.** Suppose a progression-free set \(A\subseteq[0,M)\) has size \(\delta M\). Regard it as a subset of \(\mathbb Z/(2M)\). Its ordinary midpoint equation cannot wrap because all its representatives are less than \(M\), so every modular midpoint triple is constant.

Cover \([0,M)\) by at most \(h=1+\lceil(2/\delta)\log(2M)\rceil\) translates of \(A\) modulo \(2M\). Indeed, the average translate covers a fraction \(\delta/2\) of the still-uncovered indices at each step. Give each index the color of a covering translate, then refine the coloring by its parity. Every color class is an ordinary cap and is of one parity. There are at most \(2h\) colors.

Choose distinct color labels \(p\) from an ordinary progression-free set in \([0,K)\) containing at least \(2h\) points. Behrend's bound allows \(K\le h\exp(C_1\sqrt{\log(2h)})\) after increasing the absolute constant, by applying the bound on an interval of the stated length. Choose the smallest power of two \(q\ge8K\). If \(p_i\) is the label at \(i\), mark the pixel with index
\[
           u_i=i+4Mp_i
\]
in the circle grid with \(qM\) cells. Its index modulo \(M\) is exactly \(i\), so the resulting set \(S\) is a complete \(q\)-selector. For any modular midpoint row in the marked cells, multiplying by \(qM\) and taking account of the three fractional parts gives
\[
 u_i+u_k-2u_j\equiv \eta\pmod{qM},\qquad \eta\in\{-1,0,1\}.
\]
In particular \(i+k-2j-\eta\) is a multiple of \(4M\), of magnitude at most \(2M-1\); it is zero. Then \(4(p_i+p_k-2p_j)\) is zero modulo \(q\), and its magnitude is at most \(8(K-1)<q\). The label equation is ordinary, so all labels are equal. The three low indices now have one parity, forcing \(\eta=0\), and their color class forces \(i=j=k\).

Thus all surviving rows occur in one individual interval. An interval of length \(\ell\le1/2\) contributes exactly \(\ell^2/2\) to the circle progression mass: given two endpoints in the interval, exactly one of their two modular midpoints is inside. Consequently
\[
 \mu=1/q,\qquad \Lambda(S)=1/(2q^2M),\qquad R(S)=q/(2M).
\]
This proof allows arbitrary positive \(M\). If dyadic pixels are required, take \(M\) a power of two and use monotonicity of \(r_3\) to pass to general \(N\) at the end.

## The two implications

**PROVED ON PAPER.** Assuming item 1, the [one-circle inequality](Progression-mass-and-random-deletion.md) applies to every measurable set of measure \(1/q\) and proves item 2, after adjusting the constant. Item 2 immediately gives item 3.

Assume item 3, take \(M\) dyadic, and apply the construction to \(\delta=r_3(M)/M\). Set \(L=\log M\) and \(t=\log(1/\delta)\). The preceding choices give
\[
 \log q\le t+O\bigl(\log(2+L)+\sqrt{t+\log(2+L)}+1\bigr).
\]
The predicted lower bound applied to \(R(S)=q/(2M)\) gives \(L+\log2\le C(\log q)^2+\log q\). Therefore \(\log q\gg\sqrt L\). For sufficiently large \(L\) this forces \(t\gg\sqrt L\): this holds directly if \(t>\sqrt L\), and otherwise the error in the displayed upper bound is \(o(\sqrt L)\). For arbitrary \(N\), choose the next dyadic \(M\) with \(N\le M<2N\); the change is absorbed into \(C_0\). A proof only for dyadic selectors would therefore give the full square-root-scale upper bound in the integers.

## Exact conversion of leading constants

**PROVED ON PAPER.** The reduction preserves both limiting constants after taking reciprocals and squaring. Use base-two logarithms in this section. Write
\[
 c_N=\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}},\qquad
 d_q=\frac{\log_2(1/D(q))}{(\log_2 q)^2},\qquad
 D(q)=\inf_{S\ \mathrm{complete}\ q\mathrm{-selector}}R(S).
\]
Then
\[
 \limsup_{q=2^j\to\infty} d_q=(\liminf_{N\to\infty}c_N)^{-2},
 \qquad
 \liminf_{q=2^j\to\infty} d_q=(\limsup_{N\to\infty}c_N)^{-2}.
\]
The convention is \(0^{-2}=+\infty\). The same identities hold if the infimum defining \(D\) is restricted to unions of equal dyadic pixels. Roth's theorem and the Haar deletion inequality imply \(D(q)>0\) for fixed \(q\); otherwise any integer interval would admit a cap of density at least \(1/(2q)\). Behrend's construction bounds \(c_N\) above uniformly for large \(N\).

For the first identity, take dyadic \(M\) along a sequence with \(c_M\to\liminf c_N\); passing to the next dyadic size increases the numerator by at most one. In the construction above, take the full covering budget \(h\) when choosing the palette (unused labels are harmless), so \(q\to\infty\). With \(L=\log_2 M\) the overhead gives \(\log_2 q\le c_M\sqrt L+o(\sqrt L)\). The witness gives \(\log_2(1/D(q))\ge L-\log_2 q+1\). These imply the lower inequality for \(\limsup d_q\), including the case \(\liminf c_N=0\). Conversely take a sequence \(q\) approaching \(\limsup d_q\) and a selector with \(R\le2D(q)\). Take \(N=\lfloor q^2/(2D(q))\rfloor\). Since \(\Lambda/\mu=R/q^2\), the deletion estimate gives \(r_3(N)/N\ge3/(4q)\). Thus along that sequence
\[
 c_N\le(\log_2 q+O(1))/\sqrt{\log_2(1/D(q))+2\log_2 q+O(1)}.
\]
This gives the reverse inequality.

For the uniform identity put \(C=\limsup c_N\). Given \(\varepsilon>0\), and any sufficiently large prescribed dyadic \(q\), use a dyadic \(M\) with \(\log_2 M=\lfloor(\log_2q/(C+2\varepsilon))^2\rfloor\). Its cap has density at least \(2^{-(C+\varepsilon)\sqrt{\log_2M}}\). The covering and palette overhead is \(o(\log q)\), so \(8K\le q\). Use the prescribed \(q\) rather than the smallest allowable one. This proves \(\liminf d_q\ge(C+2\varepsilon)^{-2}\). Conversely, for any positive \(b<\liminf d_q\), at every sufficiently large dyadic \(q\) a selector has \(R\le2\cdot2^{-b(\log_2q)^2}\). For each large \(N\) choose \(\log_2q=\lceil\sqrt{\log_2N/b}\rceil\). Then \(N\Lambda/\mu\le2/q^2\) and \(r_3(N)/N\ge 1/(2q)\). Hence \(\limsup c_N\le1/\sqrt b\). Taking limits proves the identity. The constructive implications use dyadic pixels, and the reverse implications apply to all measurable selectors, establishing both versions.

In particular, the [verified shifted integer bound](ShiftedCutHeadline.lean) gives \(D(q)\le2^{-(1/2.656742^2-o(1))(\log_2 q)^2}\) for every sufficiently large dyadic \(q\). This upper bound supplies examples of sparse progression mass on the precise logarithmic-square scale. The missing result is a lower bound for \(D(q)\) on that scale. [Lean-checked modular decoding](SelectorCarryDecoder.lean) · [Compilation record](../work/phase20_selector_carry_lean.log)

## A universal rate attainable in the other direction

**PROVED ON PAPER.** For every measurable \(A\) with \(\Lambda(A)>0\), and every \(\varepsilon>0\), one can retain exactly one of the four preimages of each point of \(A\), obtaining \(V\) with
\[
  |V|=|A|/4,\qquad R(V)\le(3/5+\varepsilon)R(A).
\]
Indeed, take the complete four-selector \(S\) marking the ten cells \(0,1,8,9,12,13,14,35,36,37\) of the 40-cell circle grid. **COMPUTED.** Its exact normalized mass is \(3/5\), as computed from all endpoint pairs and both inverse-doubling branches. [Exact integer checker](../work/phase20_complete_selectors.py) · [Transcript](../work/phase20_complete_selectors.log)

**PROVED ON PAPER.** Let \(n\) vary over the odd positive integers and take \(V_n=\{x:4x\in A,\ nx\in S\}\). On each four-point fibre multiplication by \(n\) permutes the four quarter translations, so exactly one point is retained over each occupied base point. If \(F\) and \(G\) are the two progression-event indicators on \(\mathbb T^2\) for \(A\) and \(S\), respectively, then
\[
 \Lambda(V_n)=\int F(4y,4t)\,G(ny,nt)\,dy\,dt
       \ \longrightarrow\ \Lambda(A)\Lambda(S).
\]
For trigonometric polynomials every nonconstant frequency from \(G(n\cdot)\) is eventually outside the finite spectrum of \(F(4\cdot)\). Approximate both functions in \(L^2\) and use Cauchy–Schwarz and Haar invariance under multiplication by an integer to obtain the limit. The exact density and limiting mass give the claim. This four-way lift is the composition of two binary choices, first selecting \(2V_n\) and then \(V_n\).

More generally let \(D(q)=\inf R(S)\) over complete \(q\)-selectors. Taking \(A\) itself to be a complete \(r\)-selector, replacing \(4\) above by \(q\), and taking \(n\to\infty\) coprime to \(q\) proves \(D(qr)\le D(q)D(r)\). A fixed improvement such as \(3/5\) at each four-way lift yields only a power of the density. Testing the scale in item 2 requires control over an entire growing family of selectors. The finite examples and the strict modular decoder are reproducible. [Exact coloring and decoding examples](../work/phase20_complete_selectors.py)

