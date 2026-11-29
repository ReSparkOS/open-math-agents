# A fourth lift forces an old point above the new height

**PROVED ON PAPER.** Use the planar tile with cutoff \(5/4\), \(\varepsilon=10^{-6}\), and \(\eta=1/60000\). Retain its old polygon union \(P\) and both complete lifts \(10,01\) over
\[
V=\{(a,b,n):a,b>0,\quad a+b+n=L=1/2,\quad \eta<n<N=1/3\}.
\]
The physical point of tag \(ij\) is \(((1-a+i)/2,(1-b+j)/2)\). Include at least one point of tag \(00\) and at least one of tag \(11\), anywhere in \(V\). Write \(Q\) for the new points. Then **no bounded height satisfying the ordinary squared-distance midpoint inequality can have \(\inf_Q h\ge\sup_P h\)**. This permits the two even tags to occupy different diagonal slices. Existence of a height interleaving old and new values remains open. [Six-piece tile and interval conventions](phase9_joint_small_c.md)

**PROVED ON PAPER.** More precisely, in the region \(a\ge1/3\), a single \(11\) point \(q\) and the odd lifts already force two explicit old points \(p,p'\) to satisfy
\[
 h(p)+2h(p')>3h(q)+25/36.
\]
This inequality has no hypothesis comparing the old and new heights and does not use a \(00\) point.

## Why the corners control a separated height

**PROVED ON PAPER.** The repeated-endpoint rows between any two lifts of the same base force their heights to agree. Denote this value by \(F(a,b,n)\). Two \(10\) endpoints and their ordinary \(10\) midpoint show that \(F\) is midpoint convex. Bounded midpoint convexity on the open convex set \(V\) gives convexity. Put \(R=F-\sup_P h\). Under the assumed separation \(R\) is nonnegative. Its supremum \(M\) is positive because the squared-distance inequality is strict on local midpoint rows with different endpoints. On any row from an old endpoint \(p\) and a new endpoint \(q\) to a new middle \(r\),
\[
 R(q)\ge 2R(r)+\|p-q\|^2.
\]

Contract the closed trapezoid \(\overline V\) about a fixed interior point by factors increasing to one. A convex function attains its maximum on each of these compact trapezoids at a vertex, and their interiors exhaust \(V\). By passing to a subsequence, there are points \(r\) approaching one specified corner with \(R(r)\to M\). It suffices to show that all points sufficiently close to that corner have an incoming mixed row. Such a row gives \(M\ge2R(r)\), contradicting \(M>0\).

Only the following two old polygons are needed. Both use coordinates \(0<x,y<1\). The lower polygon has \(x>1/2\), \(2/3<x+y<7/6\). The upper-right polygon has \(x>1/2,\ y<1/2,\ 7/6+\varepsilon<x+y<5/4\).

- **Bottom corners.** For a middle with base \((A,B,m)\) and \(m<1/10\), decrease the larger of \(A,B\) by \(2m\), obtaining \(a,b\). Both stay positive since \(\max(A,B)\ge(L-m)/2>2m\). Use the \(10\) endpoint on \((a,b,3m)\). The reflected old point is \(p=(1-A+a/2,\ 1/2-B+b/2)\). It lies in the upper-right polygon, with sum \(5/4-m/2\).
- **Top corner \(a=0\).** Fix any existing \(00\) point on base \((a,b,n)\). For a middle tending to \((0,L-N,N)\), its reflected old point tends to \((1/2+a/2,\ 1/2-(L-N)+b/2)\), strictly inside the lower polygon. Thus every sufficiently close middle has a mixed row with this endpoint.
- **Top corner \(b=0\).** If the fixed \(11\) point on \((a,b,n)\) has \(a<1/3\), the reflected old point tends to \((1-(L-N)+a/2,\ b/2)\). This is strictly inside the lower polygon, so the same argument applies.

This exhausts the four corners whenever the \(11\) point has \(a<1/3\). The argument uses no boundary regularity of the height. It also works for any bounded positive convex rank with a uniform return factor greater than one.

## Two rows in the remaining region

**PROVED ON PAPER.** Suppose a tag \(11\) point has \(a\ge1/3\). Then \(n<1/6\) and \(L-2n-a/2>0\), since \(a<L-n\). Set
\[
 d=\tfrac14\min\{N-2n,\ L-2n-a/2,\ 1/6-2\varepsilon\},\qquad
 m=2n+d,\qquad
 B=\tfrac14\min\{b,\ L-m-a/2\},\qquad A=L-m-B.
\]
Here \((A,B,m)\in V\), \(a<2A,\ A<2a,\ B<b/2\). Let \(r\) denote the tag \(10\) point on this base and \(q_{10}\) the tag \(10\) point on the original base. In ordinary coordinates the following are exact equalities:
\[
\begin{aligned}
 p+q_{11}&=2r,& p&=(1-A+a/2,\ -B+b/2),\\
 p'+r&=2q_{10},& p'&=(1-a+A/2,\ 1/2-b+B/2).
\end{aligned}
\]
The first old point is lower with sum \(3/4+m-n/2\). The second is upper right with sum \(5/4-d/2\). The vertical components of \(q_{11}\) and \(p\) differ by \(1+B-b>5/6\). Add the first height inequality to twice the second and use \(h(q_{10})=h(q_{11})\) to obtain the asserted strict gap. In particular some old height exceeds \(h(q_{11})+25/108\). The same two rows prevent even an abstract strictly decreasing rank on the mixed returns in this region.

**COMPUTED.** The accompanying exact linear-arithmetic checker verifies every displayed row, old polygon membership at both corners, the strict inequalities for both members of the two-row cycle, and its ordinary vertical separation. Run \(\texttt{python work/phase10_fourth_barrier.py}\) with \(\texttt{z3-solver}\) installed. Each test checks that its hypotheses are satisfiable before looking for a counterexample. [Standalone symbolic referee](phase10_fourth_barrier.py)
