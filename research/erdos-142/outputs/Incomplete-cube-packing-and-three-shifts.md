# A sharper three-shift bound from complete squares

**LEAN-CHECKED.** If an integer set $A\subset[0,N)$ has size $r_3(N)$ and contains no nonconstant three-term arithmetic progression, then for every $d>0$
\[
 \min\{C_A(d),C_A(5d),C_A(25d)\}\le \frac{25}{52}|A|,
 \qquad C_A(k)=|A\cap(A+k)|.
\]
In fact, for $E_k=|A|-2C_A(k)$ and each permutation $(i,j,k)$ of $(d,5d,25d)$,
\[
 2E_k+4(E_i+E_j)\ \ge\ \frac5{13}|A|.                 \tag{1}
\]
If two of the shifts have exactly half-overlap, the third satisfies $C_A(k)\le 21|A|/52$. This is a restriction on every true integer maximizer and every scale $d$. The proof does not establish an absolute bound on $r_3(N)$.


**LEAN-CHECKED.** The three-shift conclusion follows from just the ordinary integer progression-free predicate, the interval inclusion, exact cardinal maximality and positive integer scale. For an arbitrary progression-free $A$ of size $n$ in the same interval the proof gives

$$
 260\big(C_A(d)+C_A(5d)+C_A(25d)\big)\le351n+24r_3(N).
$$

In particular the smallest overlap is at most $25n/52+2(r_3(N)-n)/65$. The lock, cardinal recursion, square specialization, and finite substitution all compile in Lean 4.33.1 with its three standard axioms. [Locked neighbors](BinaryBlockNeighbors.lean) · [Cardinal recursion](IncompleteCubeRecursion.lean) · [Three-shift theorem](ThreeShiftPacking.lean) · [Kernel log](../work/phase24_three_shift_packing_lean.log)
## The packing argument

For a set $I$ of distinct positive directions write $m_I$ for the number of occupied sites outside any complete translate of its binary cube. Its fully occupied translates are disjoint components of the corresponding direction matchings. Let $k\in I$, $J=I\setminus\{k\}$, $Q$ the binary sums of $J$, and assume $k\notin Q-Q$. This condition holds at every stage for distinct powers of a common integer base at least three, also after a common positive dilation. The following recursion is the improvement over requiring each individual walk address to succeed:
\[
                         m_I\le2E_k+2m_J.              \tag{2}
\]

Call sites in full $J$-cubes good and the other $b=m_J$ sites bad. Suppose a complete block $t+Q$ has a $k$-edge to another complete block $t'+Q$. After reversing the edge if necessary, $t'=t+k+w$ for some $w\in Q-Q$. These blocks are distinct because $k\notin Q-Q$. The crucial point is that neither block can have a $k$-edge to any third site, including a bad site. To prove this use the equality
\[
                  Q+(Q-Q)=\{2a-b:a,b\in Q\}.
\]
In each binary coordinate both sides have the four digit values $-1,0,1,2$, independently. A potential occupied upward neighbor $y=t+k+u$ of the first block satisfies $y-t'=u-w=2a-b$ for $a,b\in Q$. Then $(t'+b,t'+a,y)$ is a progression in $A$, hence constant, forcing $y\in t'+Q$. A potential downward neighbor $y=t-k+u$ instead has $u+w=2a-b$, so $(t'+b,t+a,y)$ is a progression across disjoint full blocks, impossible. The symmetric argument applies to the second block. Thus good blocks having a good neighbor pair up.

If $w=0$, the pair of blocks is precisely a complete $I$-cube. Otherwise the participating fraction of either block is at most $1/2$: the $k$-edges use the intersection of $Q$ with its translate by $w\ne0$, and pairs at distance $|w|$ form a matching in the cap $Q$. All other sites of these paired blocks are $k$-unmatched. In unpaired good blocks any matched site's $k$-partner is bad. These partners are distinct because $k$-edges form a matching. Thus at most $b$ sites of the unpaired good blocks are matched. If $e_1,e_2$ count the $k$-unmatched sites of paired-incomplete and unpaired good blocks, respectively, then
\[
 m_I\le 2e_1+(e_2+b)+b\le 2E_k+2b.
\]
This proves (2).

For one direction $m_{\{i\}}=E_i$, and the two-direction square bound gives $m_{\{i,j\}}\le2(E_i+E_j)$. The latter also follows immediately from (2). In three directions it gives $m_{\{i,j,k\}}\le 2E_k+4(E_i+E_j)$. The complete eight-point cube for $(d,5d,25d)$ can be replaced on the same centers by a 13-point cap. Therefore a maximizer has at most $|A|/13$ complete cube components and $m_{\{i,j,k\}}\ge5|A|/13$. This gives (1). Averaging its three choices of $k$ yields $\sum E_i\ge3|A|/26$, hence $\sum C_A(i)\le75|A|/52$. [Kernel-checked finite replacement](SmallSaturatedReplacements.lean) · [Transfer to the integer extremum](UniversalDigitCard.lean)

At more than three scales, averaging (2) over elimination orders proves
\[
 m_I\le \frac{3\cdot2^{s-1}-2}{s}\sum_{i\in I} E_i,\qquad |I|=s\ge1,
\]
for direction sets satisfying $k\notin Q_{I'\setminus\{k\}}-Q_{I'\setminus\{k\}}$ in every subcollection $I'\subseteq I$. For consecutive powers of three of length eight the constant is $191/4$. Combining disjoint triples of consecutive powers of five gives the same $25/52$ bound on average across any $3r$ consecutive scales.

**COMPUTED.** Exact saturation in two colors can make the geometric factor 2 sharp. The cap $\{0,1,5,6,26,27,31,32\}$ has $E_1=E_5=0$, $E_{25}=4$, and all eight sites lie outside a full $(1,5,25)$ cube. This example concerns the geometric step; it makes no claim of attaining (1) in a true maximizer. Exhaustive integer enumerations also give exact maxima of the smallest of $C(1),C(5),C(25)$ across all true maximizers at nine interval sizes from 26 to 41. At $N=31$ the ratio is $1/3$; at $N=41$ the unique extremizer has overlaps $(8,2,2)$ out of 16 sites. [Reproducer](../work/phase24_incomplete_cube_packing.py) · [Full results](../work/phase24_incomplete_cube_packing.log)
