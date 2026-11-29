# A cubic square detects the signed Fourier construction at five sites

**PROVED ON PAPER.** Fix \(0<\rho\le 1/4\). On a prime field, extend the signed Fourier construction by assigning every progression-free set \(S\) of at most five sites the moment

\[
   L(X_S)=\rho^{|S|}\mathbb E_{\alpha,\beta}\prod_{x\in S}F(\alpha x+\beta),
   \qquad F(t)=1+2\cos(2\pi t/p)-\cos(4\pi t/p).
\]

The parameters are independent and uniform in the field. Set the moment to zero if the support contains a nonconstant three-term progression, and reduce powers by \(X_i^2=X_i\). For every prime \(p>10000\rho^{-4}\) these moments assign a negative value to a cubic square. The square uses only the prescribed moments through degree five, so choosing the sixth moments freely cannot repair this assignment. Its degree-four restriction at \(\rho=10^{-4}\) passes every quadratic square. [Quadratic construction](Constant-density-quadratic-primal.md)

## The witness

**PROVED ON PAPER.** Define

\[
 C_{r,t}=\frac{1}{p\rho^2}\sum_{j\in\mathbb F_p}X_jX_{rj+t}-1,
 \qquad
 P=X_0\left(\tfrac12 C_{1,1}+C_{2,1}+C_{2,-1}\right).
\]

Both factors in \(P^2\) contain \(X_0\), so the Boolean reduction uses at most five distinct sites. Write \(A=2\pi\alpha/p\) and \(B=2\pi\beta/p\). First treat repeated sites as separate Fourier factors and include every tuple. The root contributes \(\rho F(\beta)\) once. For nonzero \(\alpha\), the conditional means over \(j\) of the centered Fourier pair factors on the three lines are

\[
 2\cos A+\tfrac12\cos(2A),\qquad -\cos(A-B),\qquad -\cos(-A-B).
\]

Indeed, the first sum pairs opposite frequencies. For slope two the resonances are \(u=-2v\), with \(v=\pm1\) in the nonconstant terms. The whole bracket has conditional mean

\[
 G(A,B)=\cos A(1-2\cos B)+\tfrac14\cos(2A).
\]

The two indices in the square are averaged independently. If this last formula is used at all slopes, orthogonality gives

\[
 \mathbb E_{A,B} F(\beta)G(A,B)^2
 =\tfrac12\mathbb E_B F(\beta)(1-2\cos B)^2+\tfrac1{32}
 =-\tfrac{31}{32}.
\]

Here \(\mathbb E F=1\), \(\mathbb E(F\cos B)=1\), and \(\mathbb E(F\cos^2 B)=1/4\). These identities hold exactly for \(p\ge13\). At zero slope the correct centered bracket is \(\tfrac52(F(\beta)^2-1)\). Using \( |F|\le4\) and \( |G|\le13/4\), this changes the normalized value by at most \(5700/p\).

## Errors from coincidences and progressions

**PROVED ON PAPER.** In a pair of features the formal sites have the form

\[
 0,\quad j,\quad rj+t,\quad l,\quad sl+u
\]

with \(r,s\in\{1,2\}\), \(t,u\in\{-1,1\}\). A coincidence or a three-term progression obeys one of at most \(\binom52+3\binom53=40\) affine equations in \((j,l)\). No equation vanishes identically. If a triple meets both features, at least one summation variable occurs in precisely one site. Every other triple consists of the root and both sites from one feature. In that case the only slope identity that could give a progression identically is \(2j=2j+t\), excluded by \(t\ne0\). Coinciding sites of the same slope within a feature also have distinct intercepts. Thus at most \(40p\) of the \(p^2\) pairs are exceptional. With only one feature there are at most six exceptional indices.

On a bad tuple, the absolute difference between its Fourier product moment and its required Boolean moment is at most \(8\rho\). Each term contains the root, the Boolean moment is either zero or bounded by \((4\rho)^m\le4\rho\) for \(m\ge1\), and the same bound applies to the repeated-factor Fourier moment. The feature weights sum to \(5/2\). In \(L(P^2)/\rho\) the total error in the quadratic feature terms is at most \(2000/(p\rho^4)\); in the linear terms it is at most \(600/(p\rho^2)\). Hence

\[
 \left|\frac{L(P^2)}{\rho}+\frac{31}{32}\right|
 \le \frac{5700}{p}+\frac{600}{p\rho^2}+\frac{2000}{p\rho^4}
 \le \frac{8300}{p\rho^4}.
\]

The signed extension fails for every fixed density once \(p\) grows sufficiently large. Quintic moments other than the prescription above remain available to a different extension.

## Exact finite check

**PROVED ON PAPER, COMPUTED.** The five ordinary integers \(S=\{0,1,3,8,12\}\) also rule out a genuine probability distribution for these moments on just five sites. They contain no progression. For every prime \(p>48\) the Fourier prescription gives \(L(X_S)=-3\rho^5/4\). To check this, use the integral Fourier coefficients of \(2F\) on \((-2,-1,0,1,2)\), which are \((-1,2,2,2,-1)\). Among frequency assignments satisfying \(\sum h_i=\sum i h_i=0\) for sites \(i\in S\), the total coefficient contributions from zero, four and five nonzero frequencies are respectively \(32,16,-72\). These are all the contributions. Division by \(2^5\) gives \(-3/4\). The calculation is over ordinary integers since every weighted sum has absolute value at most \(48\). The five-site obstruction and rooted cubic square test different positivity requirements.

**COMPUTED.** Already at \(p=1000000007\) and \(\rho=1/10000\),

\[
 \frac{L(P^2)}{\rho}
  =-\frac{2973416838558033275}{4000000056000000196}.
\]

At \(p=1009\) and \(\rho=1/10\) the value is \(-626115/2036162\). The referee counts every coincidence and progression line in the two summation indices. It integrates the Fourier formula on each line and its intersection points in rational arithmetic. The direct check below also sums all parameter pairs individually. [Exact referee](../work/phase13_rooted_cubic.py)

    python work/phase13_rooted_cubic.py --prime 1000000007
    python work/phase13_rooted_cubic.py --prime 1009 --rho 1/10
    python work/phase13_rooted_cubic.py --prime 31 --rho 1/100 --direct
