# A density gap for partial abelian addition tables in the digit test

**PROVED ON PAPER.** Let \(G\) be any finite abelian group of order \(M\ge10000\). Let \(X_x,Y_w,Z_z\) be three lists of base-16 words of common length \(k\), indexed by \(G\). Fix \(0<\epsilon\le1/128\). In both endpoint lists \(X,Z\), distinct indices have relative Hamming distance at least \(15/16-\epsilon\), and every nonconstant internal triple fails at least a fraction \(5/8-\epsilon\) of the digits. Failure means the midpoint residual modulo 16 belongs to the complement of \(\{-1,0,1\}\); triples with repeated endpoints are included.

Then **more than \(1/2000\) of the pairs** \((x,z)\in G^2\) fail the digit test somewhere on the prescribed transversal triple \(X_x,Y_{x+z},Z_z\). This applies to prime cycles as well as groups with torsion of order two. It is a constant density gap for one given abelian table. The count of passing triples with other possible labels remains unrestricted by this statement. [Digit-test definition](A-digit-test-for-genuine-rounded-midpoint-rows.md) · [Stronger order bound for exactly complete tables](Complete-group-tables-in-the-robust-midpoint-test.md)

### One-digit stability

Fix a digit and write \(F(x),J(w),H(z)\) for its three values. For \(e(t)=\exp(2\pi i t/16)\), put \(f=e(F), h=e(H), j=e(2J)\). Let \(\eta\) be the fraction of pairs failing somewhere and \(P=\Pr(F(x)+H(z)\ {\rm odd})\) under independent uniform \(x,z\). On every fully passing pair the real part of the multiplicative midpoint residual is 1 for an even sum and \(\cos(\pi/8)\) for an odd sum. It can drop by at most 2 elsewhere. Thus

$$C=\Re\,\mathbb E f(x)h(z)\overline{j(x+z)}
\ \ge\ 1-\kappa P-2\eta,\qquad \kappa=1-\cos(\pi/8).$$

Assume for contradiction \(\eta\le1/2000\); this gives \(C\ge0.92\) for every digit. Use Fourier coefficients normalized by uniform probability on \(G\). By Cauchy–Schwarz in frequency and Parseval for \(j\),

$$C^2\le\sum_\chi |\widehat f(\chi)|^2|\widehat h(\chi)|^2.$$

The two arrays of squared coefficients are probability distributions, so each has maximum at least \(C^2\). The maximizing character must be the same for both, since otherwise their inner product is at most \(2(1-C^2)<C^2\) by splitting off the largest entry of the first distribution. Write \(1-u,1-v\) for their squared coefficients there and \(s=u+v<1\). The inner product is at most \((1-u)(1-v)+uv\le1-s+s^2/2\), giving

$$s\le1-\sqrt{2C^2-1}.$$

Remove this character from \(f\) and multiply by a constant phase, obtaining \(g\) with real mean \(r=\sqrt{1-u}\) and \(|g|=1\). This adjustment leaves each internal midpoint residual phase unchanged. For uniform independent \(x,d\), each \(x+d\) and \(x-d\) is independent of \(x\). Write \(g_\pm=g(x\pm d)\) and \(g_0=g(x)\). Expanding \(g_\pm=r+(g_\pm-r)\) and using Cauchy–Schwarz on the term having two centered factors gives

$$\Re\,\mathbb E g_+g_-\overline{g_0}^2
\ge r^2\Re\,\mathbb E\overline{g_0}^2-(1-r^2)
\ge 2r^4-1.$$

The last inequality uses \(\Re\,\mathbb E g_0^2=2\mathbb E(\Re g_0)^2-1\ge2r^2-1\). Each rejected digit costs at least \(1-\cos(\pi/4)\) in real-part loss. Applying this also to \(h\), the sum of the two internal rejection probabilities is at most

$$\frac{4s-2(u^2+v^2)}{1-\cos(\pi/4)}
\le\frac{4s-s^2}{1-\cos(\pi/4)}
\le\frac{8.1(1-C)}{1-\cos(\pi/4)}.$$

For the final elementary estimate put \(t=1-C\in[0,0.08]\). On this interval \(\sqrt{1-4t+2t^2}\ge1-2.05t-t^2\), as is seen by squaring: the difference of the squares is \(t(0.1-0.2025t-4.1t^2-t^3)\ge0\). At \(s_*=1-\sqrt{2C^2-1}\), \(4s_*-s_*^2=2s_*+4t-2t^2\le8.1t\); the function is increasing for \(0\le s\le s_*\).

### Averaging over digits

For digit probabilities \(p_j=\Pr(F(x)=j)\), separation of distinct \(X\) sites implies that \(\sum_j(p_j-1/16)^2\) averages at most \(\epsilon+1/M\) over digits. This is the collision probability for two independent sites minus \(1/16\), and identical sites have probability \(1/M\). Thus the squared parity bias \((\sum_j(-1)^jp_j)^2\) averages at most \(16(\epsilon+1/M)\). The same holds for \(H\), so Cauchy–Schwarz gives \(\mathbb E_iP\le1/2+8\epsilon+8/M\).

Combining the one-digit upper bound with the required failures for both internal role triples whenever \(d\ne0\), one obtains the necessary inequality

$$2(1-1/M)(5/8-\epsilon)\le
\frac{8.1}{1-\cos(\pi/4)}
\left[\kappa(1/2+8\epsilon+8/M)+2\eta\right].$$

Using \(\kappa<0.0762\), \(1-\cos(\pi/4)>0.2928\), \(M\ge10000\), and \(\epsilon\le1/128\), the right side under \(\eta\le1/2000\) is less than or equal to \(59296671/48800000\). The left side is at least \(789921/640000\), which is larger. This proves the gap.

**COMPUTED.** The checker verifies the rational enclosures and the final strict comparison. It also exhausts the internal correlation inequality for every fourth-root-valued phase map on cyclic groups of orders two and four, for every character used to remove a linear phase. These phase maps are a subclass of base-16 digits, and their correlation check uses only integers. [Exact checker](../work/phase42_dual_partial_tables.py) · [Transcript](../work/phase42_dual_partial_tables.log)
