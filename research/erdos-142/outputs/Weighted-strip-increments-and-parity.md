# A weighted density increment and a sharp loss for endpoint squares

**PROVED ON PAPER.** An arithmetic-progression-free set admits a density increment on a single half-strip of a finite vector space over an odd prime field. The increment uses the inherited weight on the ambient set. Its guarantee depends explicitly on the weighted collision probability of the occupied endpoints' coordinate parities. The construction below determines the optimal quadratic endpoint certificate of this type on short-strip intersections, including examples in an ordinary integer interval.

## Relative increment

Let \(V=\mathbb F_p^d\), \(v=|V|\), \(A\subset V\) be free of nonconstant three-term progressions, \(0\le w\le1\), \(W=\sum_Vw>0\), \(K=\sum_Aw>0\), and \(\delta=K/W\). On its support suppose \(w\) is midpoint-log-concave in \(k\) lifted linear coordinates. Concretely, lift each of \(k\) linear forms to an ordinary integer representative in a fixed cyclic interval on the support. For two supported points of equal parities in every coordinate, require their group midpoint \(m\) to satisfy \(w(m)\ge\sqrt{w(x)w(z)}\). A log-concave function of lifted coordinates on a convex support satisfies this condition. Restricting further to a cyclic interval in any new linear form preserves the condition with one additional coordinate.

Partition the occupied mass into parity cells \(A_s\), write \(K_s=\sum_{A_s}w\), and put \(c_A=\sum_s(K_s/K)^2\). Define

\[
\gamma=\delta^2c_A-\frac{\sum_{x\in A}w(x)^2}{WK}.
\]

If \(\gamma>0\), a half-strip \(H=\{x:\ell(x)-b\in\{0,\ldots,(p-3)/2\}\}\) with a nonzero linear form \(\ell\) satisfies

\[
\frac{W'}{W}(\delta'-\delta)\ \ge\ \frac{\gamma}{\pi},\qquad
W'=\sum_H w,\quad \delta'=\frac{\sum_{A\cap H}w}{W'}.
\]

In particular \(\delta'\ge\delta+\gamma/\pi\) and \(W'/W\ge\gamma/(\pi(1-\delta))\). The product bound gives the stronger joint guarantee. It allows direct iteration without selecting an arithmetic progression in a set of row indices.

**PROVED ON PAPER.** Set \(g=(1_A-\delta)w\), of mean zero. For \(h_s=1_{A_s}\sqrt w\), the absolute value of \(\sum_{x,z}h_s(x)h_s(z)g((x+z)/2)\) is at most \(v\|\widehat g\|_\infty\sum h_s^2\). This follows by Fourier inversion and Parseval with normalized coefficients. In the sum with \(1_Aw\) at the middle, only the diagonal survives. In the sum with \(w\) at the middle the contribution is at least \(K_s^2\) by midpoint log-concavity. Summing gives \(v\|\widehat g\|_\infty\ge W\gamma\).

Choose a maximizing nonzero frequency and let \(X_b=v^{-1}\sum_{x\in H_b}g(x)\) as its half-strip is translated through the \(p\) offsets. Its mean is zero. Its first Fourier coefficient has modulus \(\|\widehat g\|_\infty /(2p\sin(\pi/(2p)))>\|\widehat g\|_\infty/\pi\). Average \(X_b\) against \(1+\cos(2\pi b/p-\phi)\) with the phase chosen to align this coefficient. This nonnegative weight has mean one, so some \(X_b\) is at least the coefficient modulus. Multiplication by \(v/W\) proves the result.

## Exact limitation for every choice of weighted endpoints

**PROVED ON PAPER.** Suppose the host \(B\) is the intersection of \(k\) strips, each with integer coordinate span less than \(p/2\), and \(w=1_B\). For two endpoints in \(B\), their middle is in \(B\) if and only if all lifted parities match. Equal parities put the ordinary coordinate average in each interval. If one lifted sum is odd, the group midpoint in that coordinate differs from the ordinary average by at least \(p/2\), too far for both to lie in the interval.

Consequently the matrix on \(A\subset B\) with entries \(-g((x+z)/2)\) is \(\delta\bigoplus_s J_{|A_s|}-I\), where \(J_m\) has every entry one. Its largest eigenvalue is precisely \(\delta\max_s|A_s|-1\). Optimizing an arbitrary real endpoint weight in the normalized quadratic form gives this eigenvalue. Optimizing over arbitrary positive semidefinite endpoint kernels of trace one gives the same value. The maximizing vector is constant on a largest occupied parity cell and zero elsewhere. Thus the sharper normalized one-square bound is \(\delta^2\max_s(|A_s|/|A|)-1/|B|\); on equal cells it is exactly the earlier collision bound. This is a limitation on this Fourier-norm certificate. Other arguments may use cross-scale or non-endpoint information.

**PROVED ON PAPER.** For every \(k\), take base 13 integers with \(k\) digits. Let \(B\) consist of all digits in \(\{0,\ldots,5\}\), and \(A\) of all digits in \(\{0,1,3,4\}\). No carries occur in midpoint equations, and the latter alphabet has no nonconstant three-term progression. The host has \(6^k\) points and exactly \(6^{2k}/2^k\) ordered midpoint triples. The \(4^k\) occupied points have \(2^k\) equal parity classes. This realizes the full \(2^{-k}\) loss at every rank.

These examples are obtainable by the actual half-strip operation. Choose any prime \(p>1000\cdot13^k\). Begin with the ordinary interval \(0\le x<6\cdot13^{k-1}\). For \(j=1,\ldots,k-1\), restrict \(\lfloor p/13^j\rfloor x\bmod p\) to the \((p-1)/2\) residues beginning at \(-\lfloor p/24\rfloor\). With the \(j-1\) lower digits already restricted, the fractional part of \(x/13^j\) is \((b+u)/13\), where \(b\) is digit \(j\) counted from the right starting at one and \(0\le u\le5/12\). The arc from \(-1/24\) to \(11/24\) selects precisely \(b\le5\). The distance of every possible coordinate from either deciding boundary is at least \(1/312\), whereas approximating the character and rounding the two strip boundaries changes the comparison by at most \((x+2)/p<1/312\). Hence the resulting host is exactly \(B\). Digit-parity equivalence and lifted-strip-parity equivalence both describe the same midpoint-return relation, so their nonempty classes coincide. A loss of \(2^{-k}\) in a density gain is summable as \(k\) grows, leaving this estimate insufficient to force an improved upper bound for integer \(r_3(N)\).

## The transverse statistic

**PROVED ON PAPER.** For every real \(f\) on \(\mathbb F_p^d\), let \(\Lambda(f)=\mathbb E_{x,z} f(x)f(z)f((x+z)/2)\), \(\mu=\mathbb E f\), and \(f_\ell(t)=\mathbb E[f(x)\mid\ell(x)=t]\). Taking one representative of every projective dual line,

\[
\Lambda(f)-\mu^3=\sum_\ell(\Lambda(f_\ell)-\mu^3).
\]

Indeed every nonzero frequency belongs to one projective line and its contribution involves only itself and its double. The identity applies separately to the host weight and its restriction to \(A\). It identifies the exact total signed cubic deficit across transverse projections.

**COMPUTED.** The checker verifies the prime-group digit examples for \(k=1,2,3\) and all 18 projective contributions for an explicit weighted \(17\times17\) example. There \(w(x,y)=(12-|x-2|-|y-2|)^2/144\) on \(\{0,\ldots,5\}^2\) and \(A=\{0,1,3,4\}^2\). Starting at density \(652/1491\), the half-strip \(5y-15\bmod17\in\{0,\ldots,7\}\) retains \(986/1491\) of the weight and increases density by \(164630/735063\). Run `python work/phase14_strip_increment.py`. [Verifier](../work/phase14_strip_increment.py) · [Transcript](../work/phase14_strip_increment.log)

**PROVED ON PAPER, literature comparison.** Kościuszko's midpoint-colouring argument already selects same-parity endpoints under all Bohr characters and identifies the exponential rank loss. The results here give a weighted relative form, the exact endpoint-kernel spectrum and integer examples built by the indicated half-strip cuts. Raghavan's March 2026 preprint gives the much stronger integer upper bound \(N\exp(-c(\log N)^{1/6}/\log\log N)\) using iterated sifting and almost-periodicity. [Kościuszko, §3](https://arxiv.org/html/2610.11847v1#S3) · [Raghavan](https://arxiv.org/abs/2603.27045)
