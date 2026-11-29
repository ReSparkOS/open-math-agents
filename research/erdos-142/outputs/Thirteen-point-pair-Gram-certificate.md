# A degree-two sum-of-squares certificate on the cyclic group of order 13

**PROVED ON PAPER + COMPUTED.** On \(\mathbb F_{13}\) a positive-semidefinite matrix indexed by the constant, individual sites and unordered pairs certifies a uniform occupancy \(u\) satisfying
\[
u\le\frac{139598538565315439322}{423124358989523405825}<\frac{33}{100}<\frac13 .
\]
The certificate uses seven integer-weighted squares, with no fixed-cardinality assumption. In contrast, there are mutually consistent, genuinely progression-free laws on every four-site restriction with \(u=5/13\). These satisfy the full moment matrix on singles and even the fixed-size equations through degree three. Thus positivity for quadratic polynomials adds a constraint that all those local distributions and linear-polynomial squares miss. The density bound gives the exact integral maximum four, attained by \(\{0,1,3,4\}\). The finite maximum itself carries no novelty claim. [Exact seven-square certificate](../work/phase11_affine_gram13.json) · [Independent standard-library referee](../work/phase11_affine_gram13_verify.py)

## The relaxation and the unconditional certificate

**PROVED ON PAPER (prior work).** Erik Sjöland’s Theorem 2.2 already gives a degree-three certificate for the number of modular progressions at fixed cardinality. At thirteen residues and size five, his lower bound is \((-500+320\sqrt3)/286>0\), which already excludes five. The comparison here is between all four-site laws and the unconditioned degree-two Gram relaxation, together with rational certificates for that separation. [Sjöland, *Enumeration of three term arithmetic progressions in fixed density sets*, Theorem 2.2](https://arxiv.org/pdf/1408.1063#page=4)

**PROVED ON PAPER.** Write \(X_S=\prod_{x\in S}X_x\) for Boolean occupation variables. Multiplying two monomials gives \(X_{S\cup T}\). A genuine progression-free set has \(X_S=0\) whenever \(S\) contains a nonconstant modular three-term progression. A degree-four moment functional \(L\) has \(L[1]=1\), vanishes on these prohibited monomials, and its degree-two Gram constraint is \(L[f^2]\ge0\) for every polynomial \(f\) of degree at most two. Averaging \(L\) over the invertible affine group preserves these conditions and its mean occupancy. Write \(u=L[X_{\{0\}}]\) after this averaging.

**COMPUTED.** The permitted affine orbits of monomials through degree four have representatives
\[
\varnothing,\quad 0,\quad 01,\quad 013,\quad 014,\quad 0134,\quad 0139,\quad \{0,1,3,11\},
\]
where concatenation denotes a set of single-digit indices. The machine-readable certificate specifies seven quadratic polynomials \(f_i\) and positive integer weights \(w_i\). Each coefficient vector is constant on either all translates or all nonzero dilates of a monomial. Its entries use the orbit representatives sorted by degree and then lexicographically. The referee builds those representatives from the thirteen residues, expands every square, sets all AP-containing terms to zero, and collects the remaining terms in the eight affine orbits above. In this order the exact expansion of \(\sum_i w_i L[f_i^2]\) is
\[
(6979926928265771966100,\;-21156217949476170291250,\;0,\;0,\;0,\;0,\;0,\;0).
\]
Its nonnegativity proves the bound by division. It gives an upper certificate for the relaxation without claiming its fractional optimum.

## A smaller certificate for the impossible integer size five

**PROVED ON PAPER + COMPUTED.** Now add \(L[X_S(\sum_xX_x-5)]=0\) for \(|S|\le3\), as any distribution on sets of exactly five sites would satisfy. Let \(t=L[X_{\{0,1,3,9\}}]\), \(w=L[X_{\{0,1,3,11\}}]\). The affine reduction of these equations with \(L[1]=1\) gives the following moments in the order above:
\[
1,\ \frac5{13},\ \frac5{39},\
\frac5{156}+\frac t6+\frac w4,\
\frac5{52}-\frac t2-\frac{3w}4,\
\frac5{78}-\frac{2t}3-\frac w2,\ t,\ w.
\]
For a polynomial in pair indicators, use coefficients constant on the nonzero dilates of the seven pair types
\[
\{0,1\},\quad\{1,2\},\quad\{1,3\},\quad\{1,4\},
  \quad\{1,5\},\quad\{1,6\},\quad\{1,12\}.
\]
For example, coefficient \(+1\) on \(\{1,2\}\) means summing \(X_{\{u,2u\}}\) over the distinct unordered pairs in that dilation orbit. Take the following three polynomials, with no constant or singleton term:

| Coefficients on the seven pair types | \(L[f^2]\) from the size-five equations |
| --- | --- |
| \((0,1,-1,-1,1,0,-1)\) | \(30/13-72t-66w\) |
| \((0,1,-1,0,0,0,-1)\) | \(10/13+32t-30w\) |
| \((1,1,0,-1,0,-1,1)\) | \(-80/13+40t+96w\) |

Their sum is \(-40/13\), contradicting positive semidefiniteness. Equivalently, summing the three squares over the thirteen choices of origin would give \(-40\) for a progression-free five-set. The finite algebra can be checked without looking through possible five-sets.

## What consistent four-site restrictions miss

**PROVED ON PAPER + COMPUTED.** Put \(t=1/26,w=0\). For every four-site set \(T\) and every \(S\subseteq T\), take the probability of exactly \(S\) to be
\[
\sum_{S\subseteq U\subseteq T}(-1)^{|U|-|S|}L[X_U].
\]
The referee checks all 11,440 values. They are nonnegative, sum to one on each \(T\), and vanish on forbidden patterns. Their joint restrictions agree by inclusion-exclusion since all use the same moments. Write \(v=5/39\) for the common distinct-pair moment. The full linear-polynomial Gram matrix is positive semidefinite. Indeed \(u-v>0\) and \(u+12v=13u^2\), so the covariance matrix has eigenvalue zero in the constant direction and \(u-v\) on its orthogonal complement. Nevertheless the preceding three quadratic-polynomial squares exclude these moments and every other completion of the size-five equations.

**PROVED ON PAPER.** The earlier nine-point pivot test gives the necessary finite inequality \(s\le1+(P-1)/3\) in prime order \(P\ge11\) and permits \(s=5\) at \(P=13\). The new certificate uses modular identities specific to thirteen. It does not give an integer asymptotic upper bound. [Earlier affine-test bound](Affine-test-marginal-barrier.md)

**COMPUTED.** Run \(\texttt{python work/phase11_affine_gram13_verify.py}\). The verifier uses integer and rational arithmetic and no auxiliary solver.
