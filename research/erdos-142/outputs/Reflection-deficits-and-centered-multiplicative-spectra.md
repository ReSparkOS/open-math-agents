# Reflection deficits and multiplicative spectra at occupied centers

**PROVED ON PAPER.** Let \(p\ge5\) be prime, and let \(A\subset\mathbb F_p\) have \(n\ge2\) elements and no nonconstant three-term progression. Write \(\alpha=n/p\), \(\mu=n^2/p\). Suppose that \(|A\cap(tA+b)|\le K\mu\) for all \(b\) and all \(t\in\mathbb F_p^\times\setminus\{1\}\). The reflection bounds below need only \(t=-1\). The final multiplicative-spectrum estimate also uses the other slopes.

## The reflection count cannot attain its averaging bound

**PROVED ON PAPER.** Write \(S(b)=|\{(x,z)\in A^2:x+z=b\}|\) and \(R=\max_b S(b)\). Each \(S(2y)=1\) for \(y\in A\). Each remaining \(S(b)\) is even, since swapping the endpoints has no fixed point. Consequently
\[
 R\ge2\left\lceil\frac{n(n-1)}{2(p-n)}\right\rceil,\qquad
 K\ge R/\mu>\frac{1-1/n}{1-\alpha}.
\]
Only the last, unrounded bound is asserted strict. The counts on \(\mathbb F_p\setminus 2A\) sum to \(n(n-1)\), proving the weak inequalities.

To prove strictness, suppose equality holds in the unrounded reflection average. Then \(S(b)=R\) on \(\mathbb F_p\setminus2A\), and \(R\ge2\) since \(A\) has two distinct elements. Set \(\zeta=e^{2\pi i/p}\), \(z_j=\sum_{a\in A}\zeta^{ja}\). The Fourier identity at every \(j\ne0\) is
\[
 z_j^2=-(R-1)z_{2j}.
\]
No \(z_j\) vanishes. The indicator polynomial of a nonempty proper subset has degree at most \(p-1\) and cannot be a multiple of \(1+X+\dots+X^{p-1}\). Therefore \(w_j=-z_j/(R-1)\) satisfies \(w_{2j}=w_j^2\), and \(w_1\) is a root of unity of odd order dividing \(2^{\operatorname{ord}_p(2)}-1\).

Every odd-order root of unity in \(\mathbb Q(\zeta)\) is a \(p\)-th root. Indeed if its order is \(h\), adjoining it to \(\mathbb Q(\zeta)\) gives the cyclotomic field of order \(\operatorname{lcm}(p,h)=p^e s\), with \((p,s)=1\). Equality of degrees gives \(p^{e-1}\varphi(s)=1\), hence \(e=1,\ s=1\) because \(s\) is odd. Thus \(z_1=-(R-1)\zeta^v\) for some \(v\). The polynomial with coefficients \(1_A(j)+(R-1)1_{\{v\}}(j)\) vanishes at \(\zeta\), so its coefficients must all coincide. Since \(A\) is nonempty and proper and \(n\ge2\), this forces \(A=\mathbb F_p\setminus\{v\}\) and \(R=2\). Such a set contains three successive residues for \(p\ge5\), a contradiction.

## A quantitative inequality from the slack

**PROVED ON PAPER.** Let \(a_j=z_j/n\), \(B=\max_{j\ne0}|a_j|\). Define \(h(b)=R-S(b)\) off \(2A\) and zero on \(2A\). Then \(h\ge0\) and
\[
 E=\sum_b h(b)=R(p-n)-n(n-1).
\]
Fourier transformation of \(S=R-(R-1)1_{2A}-h\) gives, for each \(j\ne0\),
\[
 \left|a_j^2+\frac{R-1}{n}a_{2j}\right|\le E/n^2.
\]
In particular \(E/n^2\ge B^2-((R-1)/n)B\). Substituting \(R\le K\mu\) and collecting terms yields the observable bound
\[
 K\ge\frac{1-1/n+B^2+B/n}{1-\alpha+\alpha B}.
\]
This controls a recurrence between Fourier coefficients when the reflection average is nearly saturated. It supplies no growth of \(K\) with \(n\) by itself.

## Many multiplicative characters at every occupied center

**PROVED ON PAPER.** Fix any \(y\in A\), set \(S_y=(A-y)\setminus\{0\}\), and use Haar probability on the multiplicative group of size \(g=p-1\). Let \(k=n-1\), \(f_y=(g/k)1_{S_y}\), \(s_\chi=|\widehat f_y(\chi)|\), and \(C(t)=|S_y\cap t S_y|\). Write \(R_y(t)=g C(t)/k^2\). Fourier inversion gives \(R_y(t)=\sum_\chi s_\chi^2\chi(t)\); the sign convention is immaterial since the correlation equals its reflection under inversion.

One has \(C(1)=k\) and \(C(-1)=C(2)=C(1/2)=0\). In each of the three latter cases a common nonzero displacement would form a proper progression with \(y\). For \(t\ne1\), the exact identity \(1+C(t)=|A\cap(tA+(1-t)y)|\) gives \(C(t)\le K\mu-1\). Since \(\mathbb E_tR_y(t)=1\), Plancherel now yields
\[
 V_y:=\sum_{\chi\ne1}s_\chi^4=\mathbb E_t R_y(t)^2-1
 \le \frac g{k^2}\left[1+(K\mu-1)(1-1/k)\right]-1.
\]
Indeed \(t=1\) contributes \(g/k^2\) to the second moment and \(1/k\) to the first; on all other slopes use the maximum times their first moment.

Exactly \(g/(2k)\) squared Fourier mass lies on characters with \(\chi(-1)=-1\), by subtracting \(R_y(-1)=0\) from \(R_y(1)=g/k\). On these odd characters,
\[
 \sum_{\chi(-1)=-1}s_\chi^2\operatorname{Re}\chi(2)
   =\tfrac12\bigl(R_y(2)-R_y(-2)\bigr)\le0.
\]
Consequently at least one third of their squared mass lies where \(\operatorname{Re}\chi(2)\le1/2\): outside this sector the real part exceeds \(1/2\), while inside it is at least \(-1\). By Cauchy–Schwarz, this sector has at least \(g^2/(36k^2 V_y)\) characters with \(s_\chi>0\). More generally any family carrying a fraction \(\eta\) of the odd squared mass has at least \(\eta^2 g^2/(4k^2 V_y)\) members. The odd mass is positive, so the denominator is nonzero.

For bounded \(K\) and \(n\gg\sqrt p\), the last bound is \(\Omega_\eta(\alpha^{-2})\), simultaneously at **every** \(y\in A\). It measures how many multiplicative Fourier modes are needed for these rooted reflection identities. Their locations can vary with \(y\); the result gives no single common family and no bound on the full asymptotic order of \(r_3(N)\).
