# Packing patterns in progression-free sets

Write \(r_k(N)\) for the largest size of a subset of the integers \(0,\ldots,N-1\) containing no \(k\) equally spaced points with nonzero spacing. Shifting the interval by one gives the usual definition. Erdős #142 asks for an asymptotic formula for this maximum. The results below leave that question open. [Problem statement](https://www.erdosproblems.com/142)

## Packing many copies of one pattern

Let \(A\subseteq\{0,\ldots,N-1\}\) avoid \(k\)-term progressions, with \(k\ge3\). Choose any positive integer steps \(h_1,\ldots,h_r\). Let \(B\) be any set of starting points such that, for every \(b\in B\), all the integers

\[
b+\sum_{i=1}^r u_i h_i,\qquad u_i\in\{0,\ldots,k-2\},
\]

belong to \(A\). Increase the upper digit limit to \(k-1\). **Every resulting integer has a unique starting point and a unique digit vector.** The enlarged points lie between \(0\) and \(N-1+\sum_i h_i\). Counting them gives

\[
k^r |B|\le N+\sum_i h_i.
\]

For example, when \(k=3\), every pair \(b,b+h\) in \(A\) gives three positions \(b,b+h,b+2h\). For fixed \(h\), those three positions are disjoint from the three assigned to any other pair. The theorem lets this enlargement take place along all the chosen steps at once. Samuel Korsky proved the one-starting-point, three-term injectivity result in Proposition 4.1 of his preprint. The Lean statement here covers multiple starting points and every \(k\ge3\). [Korsky, *Arithmetic Progression-Free Subset-Sum Sets*](https://arxiv.org/html/2606.24139v1#S4)

**Proof.** Put \(K=k-2\) and write \(u\cdot h=\sum_i u_i h_i\). First consider an equality \(x+p\cdot h=y+q\cdot h\) in the original boxes. If \(p_i<q_i\), the length-\((K+1)\) coordinate lines through this point have different starting positions along step \(h_i\). They overlap at the point and their union contains at least \(K+2\) consecutive positions along that step. This contradicts the assumption on \(A\). Interchanging the two boxes rules out \(q_i<p_i\). Thus the coordinates agree.

Now suppose \(x+u\cdot h=y+v\cdot h\) in the enlarged boxes. Write \(s_i=\operatorname{sign}(u_i-v_i)\), and let \(p_i=K\) if \(s_i=-1\) and \(p_i=0\) otherwise. For \(j=0,\ldots,K\), the points \(y+(p+js)\cdot h\) belong to the original box at \(y\). The preceding point also belongs to \(A\), because

\[
y+(p-s)\cdot h=x+(u-v+p-s)\cdot h
\]

and every coordinate on the right is between \(0\) and \(K\). These \(K+2\) points have step \(s\cdot h\), so that step must be zero. In particular \(p\) and \(p+s\) give equal points in the original box at \(y\). The first part forces \(s=0\), hence \(u=v\) and \(x=y\).

## What the spread of the steps adds

The injectivity proof also bounds how concentrated the steps and starting points can be. Suppose \(B\) is nonempty and \(\operatorname{Var}(B)\) is the variance of a uniformly sampled starting point. Then

\[
\big(k^r|B|\big)^2
\le 1+12\operatorname{Var}(B)+(k^2-1)\sum_i h_i^2.
\]

**Proof.** Sample the starting point uniformly from \(B\) and the digits independently and uniformly from \(0,\ldots,k-1\). The resulting sum is uniform on \(M=k^r|B|\) distinct integers by injectivity. If those integers in increasing order are \(z_1,\ldots,z_M\), then \(z_j-z_i\ge j-i\) for \(j>i\). The variance is \(M^{-2}\sum_{i<j}(z_j-z_i)^2\), which is at least the variance \((M^2-1)/12\) of \(M\) consecutive integers. Independence also gives the variance of the sum as \(\operatorname{Var}(B)+(k^2-1)\sum_i h_i^2/12\). Combining these gives the inequality.

Both inequalities attain equality in every dimension for \(k=3\). Choose a single base \(0\), take \(h_i=3^{i-1}\), and let \(A\) consist of the \(r\)-digit ternary numbers with digits \(0\) and \(1\), allowing leading zeros. If a progression had nonzero step, its three terms would have all three residues at the first ternary digit where the step is nonzero. The enlarged box consists of every integer from \(0\) to \(3^r-1\). Taking \(N=1+\sum_i h_i\) gives equality in the counting bound, and consecutive enlarged points give equality in the variance bound.

## What pair counts miss

Consider these two sets.

\[
S=\{0,1,4,5,11,13\},\qquad T=\{0,3,7,11,12,13\}.
\]

They have equal numbers of ordered pairs at every signed distance. Yet \(S\) is three-term-progression-free and \(T\) contains \(3,7,11\) and \(11,12,13\). The four-point pattern \(x,x+1,x+4,x+5\) occurs once in \(S\) and never in \(T\).

This distinction occurs at arbitrarily large sizes. Take any \(L\ge1\), choose a largest progression-free \(C\subseteq\{0,\ldots,L-1\}\), and put \(m=2L\). Define \(A=\{ms+c:s\in S,c\in C\}\) and \(D=\{mt+c:t\in T,c\in C\}\). Both sets lie in an interval of length \(27L\), and both have \(6r_3(L)\) points. They have the following properties.

- The ordered pair counts still agree at every signed distance even when counted separately by the starting point's residue modulo \(2L\). This follows by fixing the low digits of both points and using the equal distance counts for the two seeds.
- \(A\) is progression-free. The low digits cannot carry into the high digits in a midpoint equation, so each digit must satisfy the midpoint equation separately. Also, \(|A|\ge(2/9)r_3(27L)\), since partitioning that interval into 27 blocks gives \(r_3(27L)\le27r_3(L)\).
- The largest progression-free subset of \(D\) has exactly \(5r_3(L)\) points. Each fixed low digit contains the triple with high digits \(3,7,11\), so at least one deletion per low digit is necessary. Deleting every point with high digit \(11\) suffices.
- The four-point pattern \(x,x+m,x+4m,x+5m\) has exactly \(r_3(L)\) starting points in \(A\) and zero in \(D\). Its shifts leave the low digit fixed.

## The missing estimate

The packing bound limits how many copies of a pattern can occur. A route to an upper bound for \(r_3(N)\) would need to show that a set of a proposed size must have enough copies sharing suitably chosen steps to violate that limit, or find a separate bound for sets with few such copies. Fixing a step in advance already fails for pairs. For any given \(h>0\), split the interval by the parity of \(\lfloor x/h\rfloor\). The larger class contains at least half the interval and has no pair at distance \(h\). This example allows other progressions. It shows why a density-only argument for predetermined steps cannot supply the missing estimate.

The Lean files verify the packing and injectivity theorems and all four properties of the pair-count construction. The variance corollary and equality example have the written proofs above.
