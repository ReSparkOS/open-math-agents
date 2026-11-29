# Complete symmetry reduction for the pair moment matrix

**PROVED ON PAPER.** Let \(p\) be an odd prime. Index the moment matrix \(M\) by \(1\), the \(p\) variables \(X_i\), and the \(\binom p2\) squarefree pair monomials \(X_iX_j\). Suppose \(M\) is real symmetric and invariant under simultaneous affine changes of the indices in \(\mathbb F_p\). Denote translations by \(T\), nonzero dilations by \(H\), and the full affine group by \(G\). Then
\[
 M\succeq0\quad\Longleftrightarrow\quad
 M\big|_{V^T}\succeq0\quad\text{and}\quad M\big|_{V^H}\succeq0.
\]
Here \(V^K\) is the space of coefficient vectors fixed by subgroup \(K\). Its orbit sums give rational test matrices whenever the original entries are rational. With \(n=(p-1)/2\), the two tests have dimensions \(n+2\) and \(n+4\). In particular, the two subgroups used in the earlier finite searches detect every negative eigenvalue of the fully symmetrized matrix. [Finite rational certificate](Thirteen-point-pair-Gram-certificate.md)

**PROVED ON PAPER.** There is an explicit case in which the first failed condition can be identified exactly. Consider the proposed moments
\[
 L_\rho[X_S]=\begin{cases}\rho^{|S|}&S\text{ has no nonconstant modular three-term progression},\\
 0&\text{otherwise},\end{cases}\qquad |S|\le4,\quad 0\le\rho\le1.
\]
For every prime \(p\ge197\), their entire degree-two Gram matrix is positive semidefinite **if and only if**
\[
 2-18\rho+78\rho^2-(9p+53)\rho^3\ge0.
\]
The largest feasible density is asymptotic to \((2/(9p))^{1/3}\). This threshold pertains only to this particular assignment of moments. Genuine large progression-free sets have quite different moments.

## The multiplicative characters and the nonzero additive frequencies

**PROVED ON PAPER.** Complexify the coefficient space. Fourier expansion for translations gives orthogonal additive-frequency spaces \(V_\xi\), indexed by \(\xi\in\mathbb F_p\). The matrix preserves each space since it commutes with translations. Write \(\pi(h)\) for the coordinate permutation induced by dilation \(h\). If \(v\in V_\xi\) for \(\xi\ne0\), then the \(p-1\) vectors \(\pi(h)v\) belong to different additive frequencies. Therefore \(w=\sum_{h\in H}\pi(h)v\) is \(H\)-fixed and satisfies
\[
 \|w\|^2=(p-1)\|v\|^2,\qquad
 w^*Mw=(p-1)v^*Mv.
\]
Projection back onto \(V_\xi\) recovers \(v\) from \(w\). Every \(H\)-fixed vector orthogonal to \(V_0\) arises this way: its other frequency components are the dilates of its component in \(V_\xi\). Thus the \(H\)-fixed complement of \(V^G\) is a scaled isometric copy of each full nonzero-frequency block. The latter has dimension \(n+1\), contributed by the singleton sites and by each of the \(n\) unoriented pair differences. Positivity for real vectors suffices since \(M\) is real symmetric.

On the zero additive frequency \(V_0=V^T\), a basis consists of the constant monomial, the sum of all singletons, and the \(n\) pair sums \(U_d=\sum_{x\in\mathbb F_p}X_{x-d}X_{x+d}\), indexed by \(d\in H/\{\pm1\}\). Dilations act on the \(U_d\) by the regular action of this cyclic quotient. There is a three-dimensional trivial-character block \(V^G\), including the sum of all pairs. Each other character \(\chi\) of \(H\) with \(\chi(-1)=1\) occurs once on this sector. The odd characters do not occur as one-dimensional summands of the full affine representation. Explicitly, with \(K_{d,e}=U_d^*MU_e\), the eigenvalue on \(\sum_d\chi(d)U_d\) for nontrivial even \(\chi\) is \(p^{-1}\sum_e K_{1,e}\chi(e)\), since each \(U_d\) has squared norm \(p\). This sum is real by symmetry. On the nonzero additive frequencies the preceding \(H\)-fixed calculation already includes the full affine representation arising from their permutation.

For an exact computational check, if \(\chi_K(z)\) denotes the characteristic polynomial of the actual restriction to \(V^K\), the decomposition gives
\[
 \det(zI-M)\,\chi_G(z)^{p-1}=\chi_T(z)\,\chi_H(z)^{p-1}.
\]
With an unnormalized orbit-sum basis, divide the determinant of the restricted quadratic form at \(zI-M\) by the product of the orbit sizes to obtain \(\chi_K(z)\).

## A two-dimensional test at large primes

**PROVED ON PAPER.** Write \(D_i=X_i-\rho\), \(P_{ij}=D_iD_j\) and \(d=\rho(1-\rho)\). These variables and the constant form a change of basis. Under the stated moment assignment all \(D_i,P_{ij}\) have mean zero, and the linear block is \(dI\). Let \(C_{i,e}=1\) if \(i\) is outside the unordered pair \(e\) and \(e\cup\{i\}\) is a progression, and zero otherwise. The cross block is \(-\rho^3 C\). For the pair block \(B\):

* Its diagonal is \(d^2\).
* Distinct overlapping pairs give entry \(-(1-2\rho)\rho^3\) when their union is an AP, and zero otherwise. Use \(D_i^2=(1-2\rho)D_i+d\).
* For disjoint pairs with four-set union \(U\), the entry is \(\rho^4\max(0,t(U)-1)\), where \(t(U)\) counts AP triples in \(U\). This follows by expanding the four centered factors.

Each pair has three possible completing sites. For the pair \(\{0,1\}\) they are \(-1,1/2,2\). Under \(p\ge11\), any four-set with at least two AP triples has exactly two. Indeed the two triples share a pair, which an affine change sends to \(\{0,1\}\). The other two sites come from its three completions. The choice \(\{-1,2\}\) gives four consecutive sites. The other two choices are equivalent under \(x\mapsto1-x\) and, after rescaling, give \(\{-2,0,1,2\}\). Checking the remaining two triples in each pattern excludes an additional AP at primes at least eleven. Hence there are \(3\binom p2\) four-sets with two APs, counted by their unique common pair and its two completions. By affine transitivity, each pair lies in eighteen of them. Each row of \(B\) has six potentially nonzero off-diagonal overlapping entries and eighteen disjoint ones.

The matrix \(C\) has column sum 3, row sum \(3(p-1)/2\), and \(CC^\mathsf T\) has constant off-diagonal entries by affine two-transitivity. Its row sum is \(9(p-1)/2\) and diagonal is \(3(p-1)/2\), giving off-diagonal 3. In particular the eigenvalues of \(CC^\mathsf T\) are \(9(p-1)/2\) on constants and \(3(p-3)/2\) on the orthogonal complement.

**PROVED ON PAPER.** For \(0<\rho<1\), the full Gram constraint reduces by the Schur complement to
\[
 B-\frac{\rho^5}{1-\rho}C^\mathsf T C\succeq0 .
\]
The all-ones pair vector is an eigenvector of both terms. The row sum of \(B\) is \(\rho^2(1-8\rho+31\rho^2)\). Hence this one direction requires
\[
 (1-\rho)(1-8\rho+31\rho^2)\ge\tfrac92(p-1)\rho^3.
\]
Equivalently this is the Gram determinant test for \(\sum_iD_i\) and \(\sum_{i<j}P_{ij}\). Expanding gives the cubic in the theorem. Its solution in \((0,1)\) is an initial interval: \((1-\rho)(1-8\rho+31\rho^2)/\rho^3\) has derivative \((-3+18\rho-39\rho^2)/\rho^4<0\). At \(\rho=1/12\) its value is 869. For \(p\ge197\) the necessary condition forces \(\rho<1/12\).

For \(0<\rho\le1/12\), the absolute off-diagonal row sum bounds the pair block below by \(\rho^2(1-8\rho-5\rho^2)I\). On the orthogonal complement of the all-ones pair vector, the largest eigenvalue of \(C^\mathsf T C\) is \(3(p-3)/2\), at most one third of its value on constants. Assuming the necessary condition, the Schur complement on that complement is at least
\[
 \frac{\rho^2}{3}(2-16\rho-46\rho^2)I>0.
\]
The constant direction and its complement are invariant, giving sufficiency. At \(\rho=0\) the assignment is the empty set. At \(\rho=1\) the singleton block is zero while its cross block is nonzero, so positivity fails. The unique positive threshold tends to zero as \(p\) grows, and the cubic then gives \(p\rho^3\to2/9\).

## What a fourth-moment correction must pay

**PROVED ON PAPER.** Fix all moments of order at most three from this assignment. Keep AP-containing four-set moments zero, and change the remaining four-set moments to \(y_U\). In the square of the total centered pair count, each legal four-set has coefficient six, from the three partitions into two pairs and their two orders. No changes enter the mixed or linear terms in the two-dimensional test. Thus every PSD correction must satisfy
\[
 \sum_{U\text{ legal},\,|U|=4}(y_U-\rho^4)
 \ \ge\ \frac{\binom p2\rho^2}{6}
 \left(\frac{9(p-1)\rho^3}{2(1-\rho)}-1+8\rho-31\rho^2\right)
 \qquad(0<\rho<1,\ p\ge11).
\]
At fixed positive \(\rho<1\) this requires a total increase of order \(p^3\). The inequality leaves open whether the required increase can be distributed while keeping every other block positive and all tested local laws feasible.

**COMPUTED.** Run \(\texttt{python work/phase12_blocks_verify.py}\). On invariant test matrices in prime orders 5, 7, 11 and 13, the script checks the exact characteristic determinant identity at two evaluation points. It also checks the incidence counts, the pair row sum and the two-dimensional determinant at seven prime orders through 211. All arithmetic is integer or rational. The universal statements above use the proofs, not extrapolation from finite checks. [Exact referee](../work/phase12_blocks_verify.py)
