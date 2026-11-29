# The complete zero-tag region certified by the two-score height

**PROVED ON PAPER.** Keep the three old polygons and both complete one-bit sheets of the seven-polygon construction. For each fixed exponent \(k\ge10000\), the largest zero-tag sheet satisfying its factor-\(5/2\) mixed-return criterion has an explicit one-variable boundary. At \(k=10000\), the resulting whole tile has area between \(0.29370458\) and \(0.29370536\). Letting the fixed exponents grow gives the integer lower bound

\[
 r_3(N)\ge N\,2^{-(c_\infty+o(1))\sqrt{\log_2 N}},
 \qquad 2.65898588611097639181<c_\infty<2.65898588611097639186.
\]

The optimality assertion concerns the two specified scores, the given five fixed polygons and the factor-\(5/2\) test. Other height inequalities and modifications of those polygons remain open. The limit argument and area calculation here are paper proofs accompanied by exact arithmetic. [Underlying geometry and integer transfer](Seven-polygon-lower-bound.md)

**LEAN-CHECKED.** At the fixed exponent 10000, Lean verifies the bound on every middle score and the eventual integer lower bound for every measurable set certified by this endpoint test and any proved lower bound on its area. The numerical evaluation of the complete region and the passage to growing exponents are separate from this formal statement. [Fixed-exponent theorem](FullZeroTagSheet.lean) · [Independent rational inner approximations](Maximum-zero-tag-score-envelope.md)

## Exact maximum over actual returns

**PROVED ON PAPER.** Use \(L=1/2,\ h=1/3,\ C=9/16,\ t=1/50,\ \lambda=7t,\ \eta=1/60000\). Write \(a+b+n=L\) on the doubled base. The base strip is \(a,b>0,\ \eta<n<h\). Each one-bit lift exists throughout the strip. Write the two-score rank as

\[
 J_k(a,n)=\max\left\{\frac{n^k}{(C-a)^{k-1}},
                \frac{(\lambda n)^k}{(t+L-a-n)^{k-1}}\right\},
 \qquad A_*(a)=\min(a/2,L-h).
\]

For a zero-tag endpoint \(q\) with parameters \((a,n)\), consider every modular midpoint row with one old endpoint \(p\) and new middle \(r\). Then

\[
 \sup_r J_k(a_r,n_r)=J_k(A_*(a),h).
\]

Indeed, write \(A=a_r,\ m=n_r\). The unique ordinary representative of \(p\) is \(v_r-v_q/2\), since both coordinates of this difference lie in \((0,1)\). Its level \(3/4+m-n/2<13/12\) forces \(p\) into the lower old polygon. The condition \(p_x=1/2-A+a/2>1/2\) then implies \(A<a/2\).

Both terms in \(J_k(A,m)\) increase with \(A\) and \(m\) in the base strip. If \(A\le A_*\), evaluate them at \((A_*,h)\). If \(A>A_*\), then \(A_*=L-h\) and \(m\le L-A\). The first score is bounded by \((L-A)^k/(C-A)^{k-1}\), a strictly decreasing function of \(A\) because \(C>L\). The second is bounded by \((\lambda h)^k/t^{k-1}\). These are the two respective corner bounds. Every actual middle has \(m<h\) and scores strictly below their corner bounds. Conversely take \(A_j\uparrow A_*,\ m_j\uparrow h\) from below. For large \(j\) these give actual one-bit middles. The corresponding \(p\) has \(p_x>1/2\) and its level tends to \(3/4+h-n/2\in(11/12,13/12)\), strictly inside the lower old band's legal range. This proves the supremum using actual modular rows.

Thus a zero-tag endpoint satisfies the return criterion against every middle exactly when

\[
                  J_k(a,n)\ \ge\ (5/2)J_k(A_*(a),h).
\]

If this fails, the sequence above supplies an actual violating row. Equality passes, since the supremum over middles is approached from below. The candidate zero tags can be added simultaneously: all possible middle bases already have a one-bit lift, the two-old-endpoint exclusion uses the base alone and every all-new row has an ordinary base midpoint with equal endpoint tags. The old bound for one-bit endpoints uses a uniform factor \(1+11/22500\) on the two ratios, and is valid for every \(k\ge10000\) after raising to the \(k\)-th power. The old height construction therefore gives a bounded measurable admissible height for each fixed \(k\). Its bound can depend on \(k\). The grid cap is \(O(q^2)\) at side \(q\), with the implied constant fixed before \(q\) varies.

## The one-dimensional area integral

**PROVED ON PAPER.** Put \(s=1-1/k\) and \(D=(5/2)^{1/k}J_k(A_*,h)^{1/k}\). Define \(T_1=D(C-a)^s\) and let \(T_2\) be the unique \(x\in(0,t+L-a)\) solving \(\lambda x=D(t+L-a-x)^s\). The lower boundary is \(T=\min(T_1,T_2)\), since each endpoint score is strictly increasing with \(n\). A vertical section runs from \(\max(\eta,T)\) to \(\min(h,L-a)\) when the latter is larger. For \(a\ge1/3\), \(A_*=L-h<a\) and both endpoint scores are below their respective corner scores by the preceding decreasing-bound argument. The area of the full zero-tag sheet in physical coordinates is

\[
 Z_k=\frac14\int_0^{1/3}\left[\min(h,L-a)-\max(\eta,T(a))\right]_+\,da .
\]

The five other physical polygons have total area \(B=1312478625317/4500000000000\). Thus the whole tile has area \(B+Z_k\).

**COMPUTED.** At \(k=10000\) an exact rational column enclosure gives

\[
 \frac{42293459828269}{144000000000000}
 \le B+Z_{10000} \le \frac{14097857033173}{48000000000000}.
\]

On an interval \([l,r]\) the lower estimate compares \(J_k(l,n)\) with \((5/2)J_k(A_*(r),h)\), and the upper estimate uses \(r,l\) in the opposite roles. The code extends the second denominator below its physical boundary by clipping it at \(t\), which preserves monotonicity. Integer arithmetic certifies the final passing and failing heights in each column. A floating-point approximation only locates the candidate bracket, and any erroneous initial guess is corrected.

## Closed expression as the exponent grows

**PROVED ON PAPER.** On the compact parameter region with denominators in \([t,C]\), the \(k\)-th root of \(J_k\) converges uniformly to \(\max(n/(C-a),\lambda n/(t+L-a-n))\). The transition at a fixed \(a\) consists of at most one height \(n\). Dominated convergence therefore gives \(Z_k\to Z_\infty\). There is a closed expression for its threshold. Define

\[
 x=\frac{1781-\sqrt{766369}}{4128},\qquad
 y=\frac{259}{1032},\qquad
 z=\frac{131-\sqrt{1561}}{300}.
\]

The limiting sections are nonempty for \(0<a<z\), with upper endpoint \(U(a)=\min(h,L-a)\). Their lower endpoint is

\[
 T_\infty(a)=
 \begin{cases}
 h(C-a)/(C-a/2),&0\le a\le x,\\
 h(t+L-a)/(h+\lambda(C-a/2)),&x\le a\le y,\\
 h(t+L-a)/(t+L-a/2),&y\le a\le z.
 \end{cases}
\]

To verify the breakpoints, the larger middle ratio on \([0,1/3]\) is \(r_1=h/(C-a/2)\) up to \(y\), and \(r_2=\lambda h/(t+L-h-a/2)\) thereafter. For a given larger ratio \(r\) the lower endpoint is the smaller of \(r(C-a)\) and \(r(t+L-a)/(\lambda+r)\). The second wins exactly when \(r(C-a)\ge t+L-\lambda C-(1-\lambda)a\). After clearing positive denominators, for \(r_1\) the sign is that of \(-16512a^2+14248a-2331\), whose smaller root is \(x\) and larger root is above \(1/3\). For \(r_2\) the sign is that of \(-51600a^2+40139a-6734\), positive from \(y\) to \(1/3\) by concavity and its endpoint values.

On the first branch \(T_\infty<h\) for positive \(a\). For \(L-h\le a\le x<11/50\), the difference \((L-a)(C-a/2)-h(C-a)\) decreases to a still positive value even at \(11/50\). On the second branch \(T_\infty<L-a\) since \(r_1<7(L-a)\). On the third this inequality is equivalent to \(150a^2-131a+26>0\), and its smaller root is \(z\). Throughout these three branches the thresholds exceed \(\eta\): each middle ratio is at least \(h/C\), while \(C-a\ge C-1/3\) and \(t+L-a\ge t+1/6\).

Hence the exact limiting area is the elementary integral

\[
 Z_\infty=\frac14\left(h(L-h)+\int_{L-h}^z(L-a)\,da-\int_0^z T_\infty(a)\,da\right).
\]

Each of the three integrands in the last term is a ratio of affine functions. For \((P+Qa)/(U+Va)\) its antiderivative is \(Qa/V+(PV-QU)\log(U+Va)/V^2\).

**COMPUTED.** Integer square-root brackets and a convergent rational series for each logarithm give

\[
 0.29370678807741707328 < B+Z_\infty < 0.29370678807741707329.
\]

Applying the same rational bounds to the logarithms and square root in \(2\sqrt{\log_2(1/(B+Z_\infty))}\) gives the coefficient bracket in the first paragraph. A second direct column enclosure of the limiting region agrees. [Exact area referee](../work/phase13_full_zero_sheet.py)

    python work/phase13_full_zero_sheet.py --den 240000

**PROVED ON PAPER.** For any \(\varepsilon>0\), choose a single finite \(k\ge10000\) with \(2\sqrt{\log_2(1/(B+Z_k))}<c_\infty+\varepsilon/2\). Apply the fixed-height integer transfer with another \(\varepsilon/2\) of slack and let \(N\) grow. This gives the claimed \(c_\infty+o(1)\) integer lower bound without taking a limit of the heights.
