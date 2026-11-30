# Rounded midpoints through one nested hierarchy of integer intervals

For an integer row $x=y-d,\ z=y+d+1$ with $d\ge0$, call level $j$ **exact** when the three bin indices $\lfloor(x+t)/B_j\rfloor,\lfloor(y+t)/B_j\rfloor,\lfloor(z+t)/B_j\rfloor$ form an arithmetic progression. We use $B_j=2^j q$, $j=0,\ldots,k$, with one common uniform offset $t$ modulo $B_k$. For gaps $z-x\ge B_k$ every exact image is a proper progression. All the bins here are contiguous integer intervals.

**PROVED ON PAPER.** Every fixed long rounded row is exact at about a third of the levels or more, with an exponential lower-tail guarantee, in one nested hierarchy. In a cap of sufficiently small diameter, nearly all rich rounded rows also persist through long consecutive runs of levels. By explicitly changing the embedding of the same incidences, one can arrange either that no row is ever exact at two adjacent levels, or that each row's entire exactness pattern has the law of independent fair bits. These are distinct statements about the original input, controlled-diameter inputs, and new integer models. They do not establish an upper bound on the initial number of rows.

### How often an arbitrary row returns

The quotient defect belongs to $\{-1,0,1\}$. Reveal $t$ first modulo $q$, then one new fair bit at a time. If the current bin indices have defect $1$ or $-1$, their two endpoints have opposite parity. After the next bit is added to all three indices and each is divided by two with the floor function, the next defect vanishes with probability exactly $1/2$. If the current defect is zero and the quotient gap is $D$, the next defect vanishes precisely when $D$ is even, regardless of the new offset bit.

Write $S_k$ for the number of exact levels among $1,\ldots,k$. For $1\le r\le k$,
\[
  \Pr(S_k<r)\le\Pr\bigl(\operatorname{Bin}(k-r,1/2)<r\bigr).                 \tag{1}
\]
On $S_k<r$, at most $r$ of the preceding states were exact, including the possible initial success. At least $k-r$ transitions therefore left a nonexact state, each returning a conditionally fair independent bit. One can reveal those draws on a separate fair-coin sequence, extending it independently after level $k$ if necessary. Its first $k-r$ draws must have fewer than $r$ successes. In particular for $r/k\to\theta<1/3$ the upper bound is $2^{-k(1-\theta)[1-H_2(\theta/(1-\theta))]+o(k)}$, with $H_2$ binary entropy.

Summing (1) with any nonnegative weights proves the existence of **one** hierarchy with at least the complementary fraction of total row weight exact on $r$ or more levels. This strengthens a separate expectation at each scale. [Single-scale quotient result](Rounded-midpoints-in-translated-integer-quotients.md)

There is a consequence for weighted deletion. At each level allow an arbitrary deletion of original sites so that the indices still occupied form a cap. The choices may depend on the complete hierarchy. At every exact level, each proper row must lose at least one of its three sites. Thus every row counted at least $r$ times meets the set of original sites deleted on at least $\lceil r/3\rceil$ levels. For an $n$-point cap each site occurs in at most $n$ unordered rounded rows: its potential partners as an endpoint have opposite parity, and pairs with this site as middle form a matching between opposite parities. Consequently the number of repeatedly deleted sites is at least $(1-\Pr(\operatorname{Bin}(k-r,1/2)<r))W_{\rm long}/n$ in that hierarchy.

### Where adjacent exact levels are possible

Take $q$ even and put $a=\lfloor(2d+1)/q\rfloor$. It has digits $a_0,a_1,\ldots$ from least to most significant. Whenever level $j$ is exact, its bin gap is the nearest integer to $(d+1/2)/B_j$. In fact, writing $d=bB_j+h$ and $u=(y+t)\bmod B_j$, the two endpoint corrections are $1_{u<h}$ and $1_{u\ge B_j-h-1}$. They coincide on one interval of residues of length $|B_j-2h-1|$. The exact gap is $b$ when $(h+1/2)/B_j<1/2$ and $b+1$ otherwise. There are no ties since $B_j$ is even. Writing $(2d+1)/q=a+\xi$, $0<\xi<1$, proves that the bin gap is even precisely when $a_{j+1}=a_j$.

Therefore a row permits no exact adjacent pair at any offset on levels $0,\ldots,k$ precisely when the lowest $k+1$ bits of $a$ alternate. Exactly $q$ residues $d\bmod B_k$ have this property. More generally exactly $q\sum_{i=0}^s\binom{k}{i}$ gap residues allow at most $s$ adjacent pairs of levels. For an arbitrary integer set $A$, write $a_v=|A\cap(v+B_k\mathbb Z)|$. At any given gap residue, the number of physical rounded rows is at most $\sum_v a_v a_{v+d}\le\sum_v a_v^2$, by counting the first endpoint and middle. This gives a dichotomy at a prescribed modulus: many rows that block adjacent returns require a residue class with correspondingly many sites, since $\sum_v a_v^2\le |A|\max_v a_v$.

### Long consecutive runs on the original set

Fix an integer $h\ge1$ and use $K$ disjoint groups of $h+2$ digits, indices $1,\ldots,J=K(h+2)$. Put $B=q2^J$ and $p_h=2^{-(h+1)}$. For group $i=0,\ldots,K-1$, write $j=2+i(h+2)$. If all digits $a_{j-1},\ldots,a_{j+h}$ agree, the midpoint identity at $j$ has probability at least $1/2$, and its bin gap is divisible by $2^h$. Indeed, its fractional position $(d+1/2)/B_j\bmod1$ lies within a quarter of an integer; rounding wipes out the $h$ low quotient bits. Conditional on $t\bmod B_{j-2}$, at least two of the four possible middle residues at level $j$ land in the contiguous success interval of length at least $B_j/2$. Once $j$ is exact, all $h$ coarser levels through $j+h$ remain exact. These blocks are disjoint and the next test reveals fresh bits.

As $d$ runs modulo $B$, those $K$ block patterns are independent fair binary strings, since each $a\bmod2^{J+1}$ occurs exactly $q/2$ times. For integers $1\le s\le R\le K$, some single hierarchy has at most
\[
 B\sum_v a_v^2\,\Pr(\operatorname{Bin}(K,p_h)<R)
 +W_{\ge B}(A)\,\Pr(\operatorname{Bin}(R,1/2)<s)                           \tag{2}
\]
long rows lacking $s$ disjoint runs of $h+1$ exact levels. For the first term count gap residues with fewer than $R$ constant blocks. For the other rows use their first $R$ eligible blocks. Conditional success probability at each test is at least $1/2$ regardless of its past, so its success count stochastically dominates the indicated binomial count. Sum the failure probabilities and choose a common offset.

In particular, suppose $W(A)=\delta n^2$, $A\subset[0,N)$ with $N\le n\delta^{-C}$ and $\log(1/\delta)\le C'(\log n)^a$ for fixed $0<a<1$. Fix $q=2$, take
\[
 h=\left\lfloor(1-a)\log_2\log n-3\log_2\log\log n\right\rfloor,\qquad
 K=\left\lfloor\frac{\log_2(\sqrt n/q)}{h+2}\right\rfloor .
\]
For large $n$, $Kp_h\gg(\log n)^a(\log\log n)^2$. Use $R=\lfloor Kp_h/2\rfloor$ and $s=\lfloor R/4\rfloor$ in (2). The two tail probabilities are $\exp(-\Omega(Kp_h))$. The occupancy contribution satisfies $B\sum_v a_v^2\le n(N+B)$, while at most $nB$ rows are too short and $B\le\sqrt n$. Thus **all but $o(W(A))$ rows** in some common hierarchy have $\Omega(Kp_h)$ disjoint runs of length $h+1$. At the square-root-log density scale this gives runs of $(1/2-o(1))\log_2\log n$ consecutive exact levels. This hypothesis on diameter also applies to the previously constructed models with diameter controlled by their own rich-row count. [Anchored model reduction](Rounded-midpoints-in-small-anchored-models.md)

### Two ordinary embeddings with opposite carry behavior

Let $A\subset[0,N)$ be any cap and take an integer $L\ge 2N$. Form the three-chart cap
\[
 E_L=33A\ \cup\ (33(A+L)+4)\ \cup\ (33(A-1+2L)+9).
\]
Its cardinality is $3n$. A zero-defect row has equal tags, as seen from $\{0,4,9\}\bmod33$. For a unit row the only tag pattern is $0,9$ at the endpoints with 4 at the middle. The high coordinate recovers exactly the original ordered row $x+z-2y=1$. In the encoding the order of the three charts is fixed. Thus its **unordered** rounded rows are in bijection with the original **ordered** unit rows. The physical left-to-middle gap is $d'=33(y-x+L)+4$.

For the first embedding take $q=2$, $B=2^{k+1}$, and choose $L$ uniformly from $B$ consecutive integers beginning at $2N+B$. Take one common independent offset $t$ uniform modulo $B$. For every original row, $d'\bmod B$ is uniform since 33 is odd. Its middle residue after translation is independent and uniform as well. Its $k+1$ exactness indicators are **independent fair bits**. At the initial even width the mean exactness over the independent gap and middle residues is $1/2$, by summing $|q-2h-1|/q$. Condition at level $j$ on both residues modulo $B_j$. After a nonexact state the next state is fair by the independent middle bit, even conditional on the new gap bit. After an exact state the independent next gap bit determines the parity of its quotient gap, which makes the next state fair irrespective of the middle bit. Induction gives the full joint law. It is a per-row law under two shared parameters; different rows need not be independent.

The resulting diameter is $O(N+B)$. One can take $k=\lfloor\log_2 N\rfloor-1$ with linear diameter. For any prescribed $r$ levels, the expected surviving fraction of all rows is exactly $2^{-r}$, whatever the original count. Also a typical row has a run of at least $r=\lfloor\log_2 k-3\log_2\log k\rfloor$ exact levels with probability tending to one: test $\lfloor(k+1)/r\rfloor$ disjoint $r$-blocks, each all-exact with independent probability $2^{-r}$. By averaging, one actual cap and one actual hierarchy enjoy this run for $1-o(1)$ of their rows. The same reasoning covers any prescribed binary word in place of all-exact.

For the opposite embedding let $q$ be a power of two exceeding $1000\cdot33N$ but at most twice that large. Choose the integer $L$ nearest to $\big((2+1/3)2^kq-4.5\big)/33$. All row half-gaps $d'+1/2$ are then within $q/10$ of $(2+1/3)2^kq$. For $0\le j<k$, the nearest integer to $(2+1/3)2^{k-j}$ is odd and the argument is at distance $1/6$ from the nearest half-integer. Thus every exact level $j<k$ has odd gap and immediately fails at its parent, for **all** rows and **every** nested offset. Conditional on an exact level zero, (1) is sharp here: every success consumes one forced failure before waiting for the next success on fair trials. The extra diameter factor is $O(2^k)$; taking $k=o(\sqrt{\log N})$ preserves a square-root-log density coefficient. Neither this embedding nor the fair one compresses an unrestricted diameter. They intertwine the same original equation with different carries.

**COMPUTED.** The standalone verifier enumerates 72,208 quotient paths, checks the sharp conditional binomial law and compares the exact bit census against all offsets. It checks 2,176 conditional four-extension tests and independently decodes the 20 rounded rows of an explicit three-chart cap. Across 64 shifts and 64 translations each of the 64 possible words occurs exactly 1,280 times. [Exact checker](../work/phase41_window_carries.py) · [Transcript](../work/phase41_window_carries.log)

