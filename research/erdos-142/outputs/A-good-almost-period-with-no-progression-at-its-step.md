# A good almost period can miss every occupied midpoint at its own step

**COMPUTED.** In the prime cycle of order 127 let \(A=\{3i,3i+1:0\le i<20\}\). Write \(C(t)=|A\cap(A+t)|\). Smooth \(C\) with weights \((1,2,3,2,1)\) on the five consecutive shifts \(-2,\ldots,2\), and call the result \(J\). Its range is 0 to 238. The shift 1 moves the peak from 238 to 236 and changes the value anywhere by at most four. With uniform probability norms,
\[
 \frac{\|J(\cdot+1)-J\|_2^2}{\|J-\mathbb EJ\|_2^2}
 =\frac{119634}{42583741},\qquad
 \frac{\|J(\cdot+1)-J\|_2^2}{\|J\|_2^2}
 =\frac{942}{1151683}.
\]
The first ratio of norms is less than 0.054. At step 1 the raw overlap already equals 20, half the set size. Yet zero sites \(y\in A\) have both \(y-1,y+1\in A\). At step 3 there are 36 such middles. The smoothing is a positive autocorrelation: with \(g(x)=1_A(x-1)+1_A(x)+1_A(x+1)\), one has \(J(t)=\sum_xg(x)g(x+t)\). Dividing the smoothing weights by nine leaves both displayed ratios unchanged. [Exact checker](../work/phase23_local_smoothing_no_step.py) · [Output](../work/phase23_local_smoothing_no_step.log)

**PROVED ON PAPER.** The relative error can be arbitrarily small, simultaneously in all \(L^r\) norms, \(1\le r\le\infty\). Take \(k\ge2\) blocks of the same form and any prime \(P>6k+2\). The function \(g\) equals two on \([0,3k-2]\), one at \(-1,3k-1\), and zero elsewhere. Consequently \(J(0)=12k-2\), \(\mathbb EJ=36k^2/P\le6k\), and \(J(0)-J(1)=2\) by summing the squared successive differences of \(g\) and dividing by two. Among its four unit jumps, two are upward and two downward. Since \(0\le g\le2\), this gives \(\|J(\cdot+1)-J\|_\infty\le4\).

For \(|t|\le\lfloor k/2\rfloor\), the peak and last bound give \(J(t)-\mathbb EJ\ge3k\). There are at least \(k\) such sites. The translated difference is supported on at most \(6k+2\) sites since \(J\) is supported on \([-3k,3k]\). Therefore
\[
 \frac{\|J(\cdot+1)-J\|_r}{\|J-\mathbb EJ\|_r}
 \le \frac4{3k}\left(6+\frac2k\right)^{1/r}
 \le \frac{10}{k}.
\]
Every three consecutive residues in the occupied interval include a missing residue, and the wraparound gap is longer than three. Thus step 1 still has zero occupied middles for every \(k\), while step 3 has \(2(k-2)\). The example tests the inference from one smoothed almost period to a progression at that same step. These sets have many progressions at other steps, and the example supplies no upper bound for progression-free sets.
