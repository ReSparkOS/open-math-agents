# Complete abelian group tables in the robust digit test

**PROVED ON PAPER.** Let \(G\) be a finite abelian group of order \(M\). Index endpoint words \(X_x,Z_z\) and middle words \(Y_w\) by \(G\). Suppose every entry of the addition table passes at every digit, so that

$$X_x(i)+Z_z(i)-2Y_{x+z}(i)\in\{-1,0,1\}\pmod {16}.$$

In each endpoint list assume distinct words differ on at least \((15/16-\epsilon)k\) of the \(k\) digits, and every nonconstant internal triple fails at least \((5/8-\epsilon)k\) digits. Failure means the digit midpoint residual lies outside \(\{-1,0,1\}\) modulo 16. The internal assumption includes repeated endpoints. Then

$$ (1/4-18\epsilon)M\le69/4-2\epsilon.$$

For odd-order \(G\) one has the stronger bound

$$ (1/2-14\epsilon)M\le53/4-2\epsilon.$$

For example, at \(\epsilon=1/128\) a complete table has \(M\le157\), or \(M\le33\) for odd order. These assertions apply to abstract word lists. They require neither an integer realization nor any rejection guarantees in the middle list.

## One digit splits into a character and a real error

**PROVED ON PAPER.** For one digit write \(F(x),H(z),J(w)\) for its three values in \(\mathbb Z/16\), in endpoint, endpoint, middle order. Fix \(d\in G\). Comparing the two passing rows at \((x+d,z)\) and \((x,z+d)\) shows that each increment \(F(x+d)-F(x)\) has circular distance at most 2 from every increment \(H(z+d)-H(z)\).

Choose real integer lifts \(A_d(x),B_d(z)\) of these increments for which every cross difference has absolute value at most 2. Indeed, fix a lift of one \(H\)-increment, put all \(F\)-lifts within 2 of it, then put all \(H\)-lifts within 2 of a fixed \(F\)-lift. The resulting cross differences have magnitude at most 6, and all reduce to \([-2,2]\) modulo 16, proving the assertion. Each of the two sets of lifts has width at most 4.

The quantity \(A_{d+e}(x)-A_d(x)-A_e(x+d)\) is a multiple of 16. Its range has width at most 12, so it is constant in \(x\). Taking means shows that \(\chi_F(d)=\mathbb E_x A_d(x)\bmod16\) is a homomorphism \(G\to\mathbb R/16\mathbb Z\). The same holds for \(\chi_H\). The difference of these two characters takes all its values within circular distance 2 of zero and hence is trivial. Indeed every nontrivial finite subgroup of the circle of length 16 contains a point at distance at least \(16/3\) from zero. The two real means chosen at each \(d\) differ by at most 2, and are congruent modulo 16, so they are equal.

Subtracting the mean from \(A_d(x)\) gives a real cocycle \(E_F(x,d)\) satisfying \(E_F(x,d+e)=E_F(x,d)+E_F(x+d,e)\). Consequently \(\phi(x)=E_F(0,x)\) has \(\phi(x+d)-\phi(x)=E_F(x,d)\). Obtain \(\psi\) from the other role in the same way. Equality of the real means gives

$$|(\phi(x+d)-\phi(x))-(\psi(z+d)-\psi(z))|\le2.$$

Averaging over the other variable bounds every difference of either function by 2. Both \(\phi\) and \(\psi\) have oscillation at most 2. Writing \(\chi=\chi_F=\chi_H\), we have \(F(x)=F(0)+\chi(x)+\phi(x)\) and \(H(z)=H(0)+\chi(z)+\psi(z)\) modulo 16.

## Parity bounds the combined variance

**PROVED ON PAPER.** Take independent uniform \(x,z\in G\). Conditional on \(w=x+z\), the real random variable \(S=\phi(x)+\psi(z)\) has the same mean for every \(w\). Its possible values sit in one translate of \(\{-1,0,1\}\). Indeed the passing constraint and the common character give this modulo 16, and the real range of \(S\) has width at most 4. The clusters of three possibilities at successive lifts have gap 14. The squared deviation from the center of this cluster equals the indicator that \(F(x)+H(z)\) is odd, since \(2J(w)\) is even. Conditional variance is at most this expected squared deviation. The law of total variance and independence give

$$\operatorname{Var}\phi+\operatorname{Var}\psi\le\Pr(F(x)+H(z)\text{ is odd}).\tag{1}$$

For independent uniform \(x,d\), the two endpoints \(x+d,x-d\) are each independent of the middle \(x\). Thus

$$\mathbb E\big(\phi(x+d)+\phi(x-d)-2\phi(x)\big)^2\le8\operatorname{Var}\phi.$$

When \(M\) is odd the two endpoints are independent of each other too, giving exactly \(6\operatorname{Var}\phi\). The real residual reduces modulo 16 to the internal digit residual of \(F\). Whenever this digit fails, the squared real residual is at least 4. The same holds for \(H\). Hence the sum of the internal failure probabilities of these two roles is at most \(2\Pr(F+H\text{ odd})\), or \(3\Pr(F+H\text{ odd})/2\) at odd order.

To average (1) over digits, write \(p_j=\Pr(F(x)=j)\). The pair separation assumption gives

$$\mathbb E_i\sum_j(p_j-1/16)^2\le\epsilon+1/M,$$

by sampling two independent sites, including their probability \(1/M\) of being identical. The squared parity bias \((\sum_j(-1)^j p_j)^2\) is at most \(16\sum_j(p_j-1/16)^2\). Cauchy–Schwarz over digits for the two endpoint roles gives \(\mathbb E_i\Pr(F+H\text{ odd})\le1/2+8\epsilon+8/M\). On the other hand the combined failure probabilities average at least \(2(1-1/M)(5/8-\epsilon)\) by testing the internal triples with \(d\ne0\). Comparing proves the two bounds.

## Partial tables

**PROVED ON PAPER.** The same argument excludes any fully accepted \((x_0+T)\times(z_0+T)\) with the prescribed group-sum labels, for every subgroup \(T\le G\) whose order exceeds the applicable bound. All metric assumptions persist on restriction, and the middle group index is shifted by \(x_0+z_0\). Consequently at most a fraction \(1-|T|^{-2}\) of \(G\times G\) can be accepted, by partitioning it into these coset rectangles. This only gives a constant loss when such a subgroup has fixed order. It gives no stretched-logarithmic upper bound for unrestricted partial tables.

**COMPUTED.** The checker enumerates primary endpoint maps on cyclic groups of orders 2 and 3 up to endpoint translations preserving the parity of their combined offset. It checks the variance and internal failure bounds exactly whenever a middle map exists. [Exact checker](../work/phase42_dual_group_tables.py) · [Transcript](../work/phase42_dual_group_tables.log)
