# Two common spacings force four occupied corners

**PROVED ON PAPER.** Let \(A\) be a finite integer set containing no nonconstant three-term arithmetic progression, \(n=|A|\), and \(0<d<e\). Write \(C(s)=|\{x:x,x+s\in A\}|\) and \(Q(d,e)=|\{x:x,x+d,x+e,x+d+e\in A\}|\). Then
\[
 Q(d,e)\ \ge\ C(d)+C(e)-3n/4.
\]
At \(A=\{0,3,4,7,20,21,23,24\}\), \(d=1,e=3\), the two overlap counts are 3 and 4 and there is exactly one four-corner set. This gives equality with a positive lower bound.

Join pairs at distance \(d\) or \(e\), coloring the two kinds of edge differently. Each color forms a matching since two incident edges of one color would give a progression. Every connected component is a path, an isolated site, or an alternating cycle. Along any four consecutive edges, write the signed steps \(s,t,s',t'\) with \(|s|=|s'|\), \(|t|=|t'|\). If both signs repeat, vertices zero, two, and four give a progression with nonzero step \(s+t\). Otherwise three consecutive steps have the form \(s,t,-s\) or \(t,s',-t\). The endpoints then differ by the other step, closing a four-cycle. Each of its vertices already has both colors, so it is an entire component. It follows that every component is a four-corner set or a path with at most four vertices. Count an isolated vertex as a path of length zero.

The total number of missing colored incidences is \(2n-2C(d)-2C(e)\). A path accounts for two, a four-corner component for none. Thus the number of vertices in paths, \(n-4Q(d,e)\), is at most twice this total. Rearrangement gives the bound.

**LEAN-CHECKED.** Lean 4.33.1 checked the universal alternating four-step argument against Mathlib's definition of progression-free integer sets. The component-counting argument above is a paper proof. [Universal local lemma](AlternatingCapPaths.lean) · [Axiom report](../work/phase23_alternating_lean.log)

**COMPUTED.** Enumeration over all 14,741 nonempty integer caps in \([0,22)\) with minimum zero checked the inequality on 1,091,012 pairs of represented spacings. The lower bound forces a positive square on 5,552 cases, and equality holds with a positive square on 744. [Finite checker](../work/phase23_two_step_squares.py)

**PROVED ON PAPER.** One limitation is sharp even at the scale of the extremal problem. Given any integer cap \(S\subset[0,M)\), attach the digit set \(D_k=\{\sum_{j<k}\varepsilon_j3^j:\varepsilon_j\in\{0,1\}\}\) to each of its members, forming \(A=3^k S+D_k\). There are \(2^k |S|\) points. The small digits have midpoint discrepancy of absolute value at most \(3^k-1\), so any progression projects to one in \(S\). Within \(D_k\) no carry occurs in the midpoint equation and all digits must agree. Each of the \(k\) distinct spacings \(3^j\) pairs up every site, giving \(C(3^j)=|A|/2\). Adjacent blocks are too far apart to contribute additional pairs.

For \(M=\lfloor N/3^k\rfloor\), take a maximum cap on \([0,M)\). Covering \([0,N)\) by at most \(\lceil N/M\rceil\) such intervals gives \(r_3(N)/|A|\le \lceil N/M\rceil/2^k\). Thus an unbounded number of perfectly paired directions can be added at cost \(O(k)\) in log inverse density when \(3^k=o(N)\). Taking \(k=o(\log(N/r_3(N)))\) preserves the leading logarithmic density along large \(N\). This shows why a step toward an integer upper bound must account for what happens after the forced four-corner patterns are removed. The general upper exponent has not changed. [Near-perfect shifts and cube stability](Near-perfect-shifts-and-cube-stability.md) · [Korsky's theorem for a prescribed cube](https://arxiv.org/html/2606.24139v1#S4)

