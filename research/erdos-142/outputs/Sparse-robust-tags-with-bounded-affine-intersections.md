# Sparse robust tags with bounded affine intersections

**PROVED ON PAPER.** For every sufficiently large prime \(M\) there is \(U\subset\mathbb F_M\) with \(h=|U|\asymp\sqrt{M\log M}\) satisfying the following simultaneously.

* If \(x+z-2y\in\{-1,0,1\}\) for \(x,y,z\in U\), then \(x=y=z\).
* Its ordered additive energy is \((1+o(1))h^4/M\).
* For **every** invertible affine map \(g\ne\mathrm{id}\), including nonzero translations, \(|U\cap gU|\le K h^2/M\) for an absolute \(K\).

An upper estimate for prescribing a logarithmically growing number of vertices gives the last assertion. The printed Bennett–Bohman Lemma 5.1 assumes a fixed number of vertices. The upper estimate needed here follows from their dynamic concentration bounds as detailed below. [Bennett and Bohman, §§4–5](https://arxiv.org/pdf/1308.3732#page=11)

## A one-sided prescribed-vertex estimate on good trajectories

Use the fixed regular 3-graph from the robust-tag construction on \(N\asymp M^2\) vertices, degree \(D\asymp M\). One designated copy of a subset \(X\subseteq\mathbb F_M\) contains the forbidden affine triples. Run the random greedy independent-set process to the deterministic time \(i=\lfloor cN\sqrt{\log N/D}\rfloor\), where \(c>0\) is a sufficiently small absolute constant. Write \(p=i/N\), \(\Delta=\sqrt D/N,\ t_j=j\Delta,\ q_j=\exp(-t_j^2)\). [Construction and the fixed-size energy counts](Filling-whole-tag-cells-in-a-prime-cap.md)

Let \(\mathcal G\) be the event that the stopped process of Bennett–Bohman has no bad step through \(i\). Its probability tends to one. On every prefix that has stayed good, the following bounds hold for some fixed \(\kappa>0\), where \(V_j\) is the set of open vertices and \(N_j(v)\) denotes the neighbors of an open vertex \(v\) in the current graph of two-element constraints:
\[
\begin{split}
 |V_j|&=Nq_j(1+O(D^{-\kappa})),\\
 |N_j(v)|/|V_j|&=2t_j\Delta+O(\Delta D^{-\kappa}),\\
 |N_j(v)\cap N_j(w)|/|V_j|&=O(\Delta D^{-\kappa})\quad (v\ne w).
\end{split}                                                        \tag{1}
\]
Here the second line uses their trajectory \(s_2(t)=2\sqrt D\,t e^{-t^2}\) and the degree estimate (9); the third uses (11) for \(C_{2,2\to1}\le D^{1/2-\epsilon/2}\). Choose \(c\) sufficiently small to absorb \(q_j^{-1}\), the error functions in (8)–(9), and powers of \(\log N\) into a smaller power of \(D\). These are precisely the polynomial-saving estimates used in the waiting-step calculation of their §5. The bounds are uniform in the individual open vertices. [Dynamic estimates (7)–(11) and their stopping time](https://arxiv.org/pdf/1308.3732#page=12) · [Application to prescribed sites](https://arxiv.org/pdf/1308.3732#page=21)

Fix any constant \(A\). Uniformly over sets \(S\) of \(L\le A\log N\) distinct vertices,
\[
              \Pr(\mathcal G,\ S\subseteq I_i)\le (1+o(1))p^L.     \tag{2}
\]
To prove this, prescribe an ordering of \(S\) and \(L\) distinct steps \(1\le s_1<\cdots<s_L\le i\) for its choices. Keep only prefixes still good and compatible with these choices, with every unchosen requested vertex still open. At a scheduled step \(s\), continuing has conditional probability at most \((1+O(D^{-\kappa}))e^{t_{s-1}^2}/N\). At a free step \(j+1\), suppose \(\ell\) requested vertices remain. Choosing a current two-neighbor of any of them closes that requested vertex. Bonferroni and (1) bound the continuation probability above by
\[
 \exp\{-2\ell t_j\Delta+O(L^2D^{-\kappa}\Delta)\}.
\]
Other ways of losing compatibility can only decrease this upper bound. The bounds apply to each admissible prefix separately, so multiplying them bounds the specified event without conditioning on the eventual good event.

For a vertex requested at step \(s\), \(\sum_{j=0}^{s-2}2t_j\Delta=t_{s-1}^2-(s-1)\Delta^2\). Omitting all earlier scheduled steps changes this sum by at most \(2L t_i\Delta\) per vertex. Thus the total negative term from free steps cancels the positive exponent \(\sum_{a=1}^L t_{s_a-1}^2\) up to \(O(L^2t_i\Delta)\). The accumulated error in the logarithm is
\[
 O\big(LD^{-\kappa}+L^2D^{-\kappa}t_i+L^2t_i\Delta\big)=o(1).
\]
The probability on good paths for a prescribed order and time list is at most \((1+o(1))N^{-L}\). The bound is uniform over the lists; summing over at most \((i)_L\) choices proves (2). The good event is shared across all tests, so its small failure probability is paid just once.

## Testing every affine map

For a fixed nonidentity affine permutation \(g\) of \(\mathbb F_M\), form the graph with unordered edges \(\{x,gx\}\) whenever \(x,gx\in X\) and \(x\ne gx\). It has maximum degree two and at most \(M\) edges. There is at most one fixed point. Each unordered edge accounts for at most two directed pairs. Greedily selecting an edge of a graph of maximum degree two deletes at most three edges including itself. Thus if \(|U\cap gU|>6k+1\), the selected vertices contain the endpoints of a matching of size \(k\) in this graph.

There are at most \(\binom{M}{k}\) such matchings. Bound the probability on \(\mathcal G\) for any one by \((1+o(1))p^{2k}\), using (2). The total probability on \(\mathcal G\) that any of the fewer than \(M^2\) permutations fails is at most
\[
         (1+o(1))M^2\big(eMp^2/k\big)^k.
\]
Since \(Mp^2\asymp\log M\) with absolute constants, choosing \(k=\lceil B\log M\rceil\) for a sufficiently large fixed \(B\) makes this tend to zero. The singleton and proper-parallelogram tests of the robust-tag construction give, with probability tending to one, the stated size, robustness and minimal energy on the designated copy. Intersect the three events to conclude. In particular the constant \(K\) stays fixed while the energy ratio tends to one.

This result concerns the sparse initial tags. The previously established near-extremal lifting argument uses much denser tags to get uniform concentration over all affine maps. Substitution of \(h\asymp\sqrt{M\log M}\) into its sufficient variance condition does not by itself transfer the simultaneous conclusions to near-extremal density. [Near-extremal moment construction](Controlling-all-fixed-difference-moments-in-near-extremal-caps.md)
