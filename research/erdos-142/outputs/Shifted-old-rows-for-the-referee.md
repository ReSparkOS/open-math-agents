# Two midpoint inequalities for the shifted old polygons

**PROVED ON PAPER.** Take \(A=125/192\), \(B=221/192\), \(c=245/192\) and \(\varepsilon>0\). Write \(s_p=p_1+p_2\). All points lie in the open unit square, satisfy \(s_p<c\), and belong to one of the following polygons.

| Polygon | Conditions |
|---|---|
| Lower | \(p_1>1/2,\quad A<s_p<B\) |
| Upper right | \(p_1>1/2,\quad p_2<1/2,\quad s_p>B+\varepsilon\) |
| Upper left | \(p_1<1/2,\quad p_2>1/2,\quad s_p>B+\varepsilon,\quad s_p+p_1>3/2+\varepsilon\) |

Suppose \(x,z\) are the endpoints and \(y\) is a modular midpoint, so \(x+z-2y\in\mathbb Z^2\). Set \(v=(x+z)/2\), the ordinary midpoint. Every coordinate of \(y-v\) is \(0\) or \(\pm1/2\). The two arguments below adapt the level and folded-coordinate proofs of EHPS to the displayed polygons. [EHPS, §4, Lemmas 4.4 and 4.6 and Corollary 4.7](https://arxiv.org/html/2406.12290v1#S4)

### 1. The ordinary levels satisfy \(s_x+s_z\ge 2s_y\)

Suppose \(s_y>s_v\). Then \(s_y\ge s_v+1/2\). If either endpoint is upper, its level exceeds \(B\), and the other endpoint has level greater than \(A\). Consequently
\[
s_y>(A+B)/2+1/2=c+1/8,
\]
contrary to \(s_y<c\).

Both endpoints must therefore be lower, giving \(v_1>1/2\). Raising its first coordinate by \(1/2\) would take \(y\) outside the unit square. The only way to increase the total level is consequently \(y_1=v_1,\ y_2=v_2+1/2\). Now both coordinates of \(y\) exceed \(1/2\), so \(y\) can belong only to the lower polygon. But \(s_y=s_v+1/2>A+1/2=B\), contradicting its upper boundary.

### 2. At close endpoint levels the folded-square residual is nonnegative

Put \(g(t)=(t\bmod \tfrac12)^2\) with remainder in \([0,1/2)\). Assume \(|s_x-s_z|<\varepsilon\). The claim is
\[
R=g(x_1)+g(z_1)-2g(y_1)-(x_1-z_1)^2/2\ \ge 0 .
\]
Half-periodicity gives \(g(y_1)=g(v_1)\). If the first coordinates of both endpoints belong to the same half interval, \(g\) restricts there to a single translated square, and the ordinary midpoint identity gives \(R=0\).

Otherwise interchange the endpoints so that \(x_1>1/2>z_1\). The point \(z\) is upper left. The level gap forces \(x\) to be upper right, since a lower point has level below \(B\). The slant on \(z\) and the endpoint level difference give
\[
x_1+z_1>x_1+3/2+\varepsilon-s_z>3/2-x_2>1.
\]
In particular \(v_1>1/2\). Evaluate the midpoint identity for the single square \(q(t)=(t-1/2)^2\). At \(x_1\) and \(v_1\), \(g=q\). Hence the whole residual is
\[
R=g(z_1)-q(z_1)=z_1-1/4>0.
\]
The last inequality follows from \(2z_1+z_2>3/2+\varepsilon\) and \(z_2<1\). This proves the folded estimate for every close-level row, including the zero-total-carry rows needed in the height argument.

**LEAN-CHECKED.** The compiled proof gives the ordinary squared-chord gain for the height \(24s_p^2/\varepsilon^2+6g(p_1)\) on this entire shifted old set for \(0<\varepsilon<1/48\). [Formal old-height theorem](ShiftedCutOldHeight.lean)
