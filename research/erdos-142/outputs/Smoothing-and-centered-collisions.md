# What smoothing can detect about progressions

**PROVED ON PAPER, with a finite certificate.** In every dimension $k\ge1$ there are two equally large subsets of $\mathbb F_{19}^k$ having the same overlap with **every translate**. One has no proper three-term progressions. The other has $18^k-6^k$ ordered proper progressions. Their translation data therefore agree even when averaged on every subspace of every possible flag. The statistic below separates them by measuring the two endpoints around the same occupied centre.

## Identical pair data at all scales

**COMPUTED.** Take the following subsets of $\mathbb F_{19}$.

$$
A=\{0,9,11,12,16,17\},\qquad B=\{0,1,2,4,7,12\}.
$$

For $d=1,\ldots,9$ the common overlap $|S\cap(S+d)|$ is $(2,2,2,1,2,1,2,2,1)$. Negative steps have identical overlaps and the overlap at zero is six. For these nine steps the counts of occupied centres $y$ with $y-d,y+d\in S$ are all zero for $A$; for $B$ they are $(1,1,1,0,1,0,1,1,0)$. Of the 57 six-element sets with this exact pair profile, 19 have zero unordered proper progressions and 38 have six. Exhaustion shows that 19 is the smallest odd prime whose **cyclic group** admits a progression-free set with the same pair profile as a set containing a proper progression. The checker translates candidates to contain zero. Reflecting about an occupied centre bounds the size of a progression-free candidate by $(p+1)/2$. [Exact enumeration](../work/phase18_homometric_smoothing.py) · [Reproduced results](../work/phase18_homometric_smoothing.log)

**PROVED ON PAPER.** Put $A_k=A^k$, $B_k=B^k$, and write $R_S(d)=|S\cap(S+d)|$. Both $R_S$ and the number of ordered progressions including the diagonal multiply under Cartesian products. The two pair profiles therefore agree on all of $\mathbb F_{19}^k$, while the ordered counts are $6^k$ and $18^k$. The common density is $\alpha=(6/19)^k$. Relative to $\alpha^3 |G|^2=(216/19)^k$, their total progression counts are $(19/36)^k$ and $(19/12)^k$, respectively.

For every pair of convolution kernels $K,L$, the complete function of $t$ given by $\langle 1_S*K,\tau_t(1_S*L)\rangle$ is determined by $R_S$. This follows by expanding the two sums. It includes the energy of a smoothed indicator, the distance between two smoothings, and the error under any shift. For a subgroup $H$, the collision probability for two independent uniform samples from $S$ to lie in the same $H$-coset is

$$
\sum_{C\in G/H}\frac{|S\cap C|^2}{|S|^2}
=\frac{1}{|S|^2}\sum_{d\in H}R_S(d).
$$

Thus the two sets have identical collision entropies for every subgroup quotient. Any procedure choosing successive scales using only those translation-averaged pair measurements receives precisely the same answers for the two sets.

## An exact test using occupied centres

**PROVED ON PAPER.** Let $f=1_S$ in a finite abelian group, let $y$ be uniform on the group, and independently sample a step $d$ from a symmetric probability law $\mu$. To count only proper progressions assume the support has $2d\ne0$. Set

$$
\alpha=\mathbb E f(y),\qquad C=\mathbb E f(y)f(y+d),\qquad
T=\mathbb E f(y)f(y+d)f(y-d).
$$

Partition the steps into sign-invariant cells. In a cell containing $d$, let $p_j(y,d)$ be the conditional $\mu$-probability that $y+d'\in S$ at partition level $j$. Refine through nested partitions ending in the sign pairs $\{d,-d\}$. Define

$$
K_j=\mathbb E f(y)p_j(y,d)^2,\qquad
L_j=\mathbb E f(y)\bigl(2p_j(y,d)-1\bigr)_+ .
$$

Here $K_j$ is the probability that the centre is occupied and two independent steps *from the same selected cell* both find occupied endpoints. The following identities and bounds quantify what refinement buys.

$$
\begin{aligned}
K_{j+1}-K_j&=\mathbb E f(y)(p_{j+1}-p_j)^2,\\
T&=2K_{\rm last}-C=L_{\rm last},\\
L_j&\le L_{j+1}\le T,\qquad
0\le T-L_j\le\sqrt{\alpha(K_{\rm last}-K_j)}.
\end{aligned}
$$

Indeed $p_j$ is the conditional expectation of $p_{j+1}$, which gives the first identity and Jensen monotonicity. At the last partition $p=(f(y+d)+f(y-d))/2$. Then $2p^2-p=f(y+d)f(y-d)=(2p-1)_+$. For the error estimate use $(2p-1)_+=p-1/2+|p-1/2|$. The linear terms cancel in expectation, and Cauchy–Schwarz bounds the remaining difference by $\sqrt{\alpha\,\mathbb E f(y)(p_{\rm last}-p_j)^2}$.

In particular, $K_j>C/2$ at **any** scale forces proper progressions. Alternatively one occupied centre with $p_j>1/2$ in a positive-weight cell suffices. An AP-free set has the exact remaining sum of increments $C/2-K_j$. Proving that a coarse partition exceeds this budget from density assumptions alone remains open. For an integer set, the finite counting version uses zero extension on $\mathbb Z$ and sums over centres in $S$; equivalently embed the interval in a cyclic group large enough to avoid wrap-around for the specified steps.

**COMPUTED.** In the displayed $\mathbb F_{19}$ example give $d=\pm i$ weight proportional to $i$, $1\le i\le9$. Both sets have $C=71/855$. Splitting off the single sign pair $\{1,-1\}$ already raises $L_j$ to $1/855$ for $B$, while it stays zero for $A$. At the final partition their exact $T$ values are $26/855$ and zero. [Rational probability checks](../work/phase18_homometric_smoothing.log)
