# True progressions after quotienting rounded midpoint rows

**PROVED ON PAPER.** At any prescribed integer scale \(q\), a randomly translated partition into bins of width \(q\) or \(2q\) sends at least one third of the long occupied lower-rounded midpoint rows to genuine three-term progressions of occupied bin indices, in expectation. A larger finite family of widths raises the guarantee arbitrarily close to one half. This concerns adjacent intervals of integers. A fixed chain of residue fibres, obtained by reading the low bits, can instead lose all rounded rows in its children. [Residue-fibre obstruction](Independent-caps-and-rounded-midpoint-scales.md)

Let \(A\subset\mathbb Z\) have \(n\) elements. Write \(W(A)\) for the number of pairs \(x<z\) in \(A\) with \(z-x\) odd and \(y=(x+z-1)/2\in A\). For \(M\ge1\) let \(W_{\ge M}(A)\) count these pairs with \(z-x\ge M\). For a positive integer \(B\), choose \(t\) uniformly modulo \(B\) and use the quotient map \(f_{B,t}(x)=\lfloor(x+t)/B\rfloor\). A proper image has three distinct indices with \(f(x)+f(z)=2f(y)\).

## Exact one-row probabilities

**PROVED ON PAPER.** Write \(x=y-d,\ z=y+d+1\). The probability of the exact midpoint identity is
\[
 P_B(d)=\frac{|B-2(d\bmod B)-1|}{B}.
\]
Indeed, write \(d=aB+h\), \(0\le h<B\). For the middle residue \(u=(y+t)\bmod B\), the quotient defect equals
\[
 -1_{\{u<h\}}+1_{\{u\ge B-h-1\}} .
\]
The two indicators agree for exactly \(|B-2h-1|\) values of \(u\). Whenever \(z-x\ge B\), the endpoint indices differ, and an exact image is proper.

Set \(\phi(v)=1-2\|v\|_{\mathbb R/\mathbb Z}\). The formula reads \(P_B(d)=\phi((2d+1)/(2B))\), so \(P_q(d)=|2P_{2q}(d)-1|\). Give width \(q\) probability \(1/3\) and width \(2q\) probability \(2/3\). The inequality \(|2v-1|+2v\ge1\) gives survival probability at least \(1/3\) for every row, wherever its middle lies.

## A scale family approaching one half

**PROVED ON PAPER.** Take \(m\ge2\) and \(M\) divisible by \(1,\ldots,m\). Choose \(B=M/j\) with probability \((m+1-j)/\binom{m+1}{2}\) for \(1\le j\le m\), then choose \(t\) as above. Put
\[
\kappa_m=\frac{\binom{\lfloor(m+1)/2\rfloor}{2}+\binom{\lceil(m+1)/2\rceil}{2}}
                  {\binom{m+1}{2}} .
\]
Every row survives with probability at least \(\kappa_m\), which tends to \(1/2\). To prove this, put \(v=(2d+1)/(2M)\) and separate the circle into two semicircles by a uniform rotation. Two sites at separation \(jv\) have the same color with probability \(\phi(jv)\). Among \(0,v,\ldots,mv\), at least the numerator defining \(\kappa_m\) of the unordered pairs have the same color, counted with multiplicity. Averaging proves the claim.

For fixed \(m\), the guarantee is sharp as \(M\) grows through multiples of \(1,\ldots,m\). Choose an odd gap \(2d+1\) within 1 of \(3M\). Then \(v\) approaches \(1/2\) modulo one. The alternating coloring at \(v=1/2\) has the two class sizes in the formula, and \(\phi\) is continuous. The three points \(\{0,d,2d+1\}\) are a cap with a single long rounded row for \(d\ge3\).

More generally, no prescribed finite probability distribution on widths with uniform offsets gives a guarantee larger than \(1/2\) for every long row. Average \(d\) over a common period of the widths. Directly summing \(P_B(d)\) gives \(1/2\) for even \(B\) and \((B^2-1)/(2B^2)\) for odd \(B\). A minimizing residue can be made arbitrarily large. The dyadic restriction has a smaller ceiling: for \(B=q,2q,\ldots,2^kq\) at fixed \(k\), choose \(d+1/2\) within \(1/2\) of \(2^kq/3\), plus a sufficiently large multiple of \(2^kq\). At every listed width, \(P_B(d)=1/3+O(1/q)\), since \(\phi(2^j/3)=1/3\) for every \(j\ge0\).

## Weighted deletion and a power-saving class

**PROVED ON PAPER.** For a chosen quotient write \(a_i=|A\cap f^{-1}(i)|\). Let \(E_{B,t}(A)\) be the minimum number of original sites to delete so the remaining occupied bin indices form an ordinary progression-free set. One may pay \(a_i\) to remove an entire bin, since partial deletions leave the same index occupied. Then
\[
\begin{split}
 \kappa_m W_{\ge M}(A)&\le
 \mathbb E_{B,t}\sum_{i<j<k,\ i+k=2j}\min(a_i a_j,a_i a_k,a_j a_k),\\
 \kappa_m W_{\ge M}(A)&\le n\,\mathbb E_{B,t} E_{B,t}(A).
\end{split}
\]
For the first inequality, any two entries of a physical rounded row determine the third. For the second, each properly mapped row loses an entry in any deletion making the projection progression-free. One fixed site can belong to at most \(n\) rounded pairs: as an endpoint it has at most the number of sites of opposite parity as partners; as middle, reflection pairs form a matching between the two parity classes, so there are at most the number of sites of its own parity. Finally \(W-W_{\ge M}\le n\lfloor M/2\rfloor\), by enumerating odd positive endpoint gaps from each left endpoint.

Consequently, any class of integer caps that admits a width family as above with \(M=O(n^{1-\epsilon})\) and \(\mathbb E E_{B,t}(A)=O(n^{1-\epsilon})\) satisfies \(W(A)=O(n^{2-\epsilon})\), uniformly even when individual bins have different contents. Equivalently, a large rounded count forces weighted distance from every cap in at least one of the translated quotients at **each** admissible scale. The width \(M\) and the family can be prescribed before seeing the cap. Unrestricted caps need not have small deletion cost. [Why the unrestricted rounded bound would strengthen the integer Roth bound](Rounded-midpoints-and-the-original-progression-count.md)

The cost of ignoring short rows has the correct power even when every projection needs zero deletions. Fix \(m\) and \(q=M/m\). There are caps \(D\subset[0,q)\) with \(|D|=q^{1-o(1)}\) and \(W(D)\ge q^{2-o(1)}\). For a direct construction take a Behrend cap \(X\subset[0,\lfloor q/40\rfloor)\) of size \(q^{1-o(1)}\); averaging the reflected label \(2u-v\) over translates \(Y=X+s\) gives at least \(|X|^3/O(q)\) incidences for some \(|s|\le q/20\). The tagged union \(4X\cup(4Y+1)\) is a cap of diameter less than \(q\), and its rounded count includes those incidences. Translate it into \([0,q)\). [Independent-cap tagging proof](Independent-caps-and-rounded-midpoint-scales.md) · [Behrend lower bound](https://doi.org/10.1073/pnas.32.12.331)

Place arbitrary translates of copies of this internal cap inside the bins \(4Mc+[0,q)\) for \(c\) in any integer cap \(C\) (using the unshifted copy is enough). The union is a cap by the separation of the high digits and contains at least \(|C|W(D)\) rounded pairs. At every allowed width \(B=M/j\) and every offset its support is contained in a translate of \(4jC+\{0,1\}\), itself a cap because the low discrepancy has size at most two. Thus all the deletion costs vanish, while \(W(A)\ge n M^{1-o(1)}\) for \(n=|C||D|\). For any fixed \(0<\epsilon<1\), choosing \(|C|=\lceil M^{1/(1-\epsilon)}/|D|\rceil\) gives \(M\le n^{1-\epsilon}\) and \(W(A)\ge n^{2-\epsilon-o(1)}\).

**COMPUTED.** The verifier checks the one-row probabilities and doubling identity through width 35, the \(m\)-width mixture through \(m=8\), and both weighted inequalities by exhaustive minimum deletions for every subset of \([0,10)\) in two scale families. [Exact Python verifier](../work/phase40_rank_rounded_quotients.py) · [Transcript](../work/phase40_rank_rounded_quotients.log)
