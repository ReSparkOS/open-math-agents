# A cancellation obstruction for rooted cubic squares

**PROVED ON PAPER.** Let p be prime and put

    M(r,b) = p⁻¹ Σₜ Xₜ X_{rt+b},                 r≠0 in 𝔽ₚ.

Consider cubic polynomials X₀(C+L+Σ w(r,b) M(r,b)), where C is a constant and L is any linear polynomial. Square them, average each square over all invertible affine changes of sites, and take a positive linear combination. Reduce by Xᵢ²=Xᵢ and discard supports containing a proper three-term progression. The following statement applies to every progression-free set and every putative assignment of its remaining moments.

Merge a feature and its inverse, M(r,b)=M(1/r,−b/r). Also remove M(1,0), which is linear, and absorb the features with b=0, r∈{−1,2,1/2} into the constant at the occupied root: X₀M(r,0)=X₀/p. Let K be the total number of distinct remaining feature types used across the squares. If p>120K²+41, **all legal fifth-order coefficients vanish if and only if all remaining feature weights vanish in every square**.

In particular two cubic tests that give opposite signs on a particular proposed fifth-moment table cannot in general be combined to eliminate those moments. This theorem excludes that strategy for the entire stated family, including the [signed two-harmonic test](Cubic-square-against-naive-Fourier-moments.md). It does not give an upper bound on r₃. Pair averages with a fixed endpoint have slope zero and are outside the family, as are tests whose inequality bounds the fifth moments instead of eliminating them.

## The exact quintic coefficient

**PROVED ON PAPER.** Label five distinct legal sites x,y,z,u,v. For two feature types (r,b),(s,e), put

    A = z−r y+(r−1)x,          B = v−s u+(s−1)x.

The multiplicity for these ordered roles is the number of h≠0 solving A=hb and B=he. Indeed x fixes the translated root, h is the dilation, and each of the two summation indices is then uniquely determined. The coefficient of the five-set, multiplied by p³(p−1), is the sum of that multiplicity times w(r,b)w(s,e) over all 120 assignments of its sites to roles and all ordered feature pairs, summed with the positive square weights. This formula gives an exact test at every prime irrespective of K.

When at least one intercept is nonzero, the support of the multiplicity lies on a hyperplane. Its normal, in the order x,y,z,u,v, is

    ( e(r−1)−b(s−1),  −re,  e,  bs,  −b ).                  (1)

If both intercepts vanish, the support is the codimension-two space A=B=0.

## Translated features

**PROVED ON PAPER.** The square of a single feature with b≠0 has a hyperplane whose normal is proportional to (0,−r,1,r,−1). Its nonzero entries form two opposite pairs. When both intercepts of a mixed term are nonzero, the only possible zero entry of (1) is its first. If the other four entries form opposite pairs, precisely these possibilities can occur, allowing overlaps between the cases:

| Pairing of the indicated four coefficients | Consequence |
| --- | --- |
| −re pairs with e, and bs with −b | r=s=1, so both features are translations. |
| −re pairs with bs, and e with −b | e=b and r=s. |
| −re pairs with −b, and e with bs | rs=1 and e=−b/r, so the features are inverses. |

A term with just one nonzero intercept has at most three nonzero coefficients in its normal. It cannot share the hyperplane of a translated diagonal. Terms with two zero intercepts have smaller dimension.

First consider the diagonal type with normal (0,1,1,−1,−1), up to coordinate permutation and nonzero scaling. A translated diagonal has this type exactly when r=1 or r=−1. Two translations can have this mixed type only for e=±b, in which case they are identical or inverse. The table shows that after merging inverses every matching term has a squared coefficient with positive sign. Therefore cancellation forces the weights of every translation and every translated reflection to vanish in every square. With translations gone, the table says the same thing about the diagonal hyperplane of any other translated feature.

To justify isolating a hyperplane, fix the role assignment of the chosen diagonal. Its space has p⁴ points. Intersecting it with any different hyperplane or any of the codimension-two support spaces removes at most p³ points. There are at most 120K² such ordered feature-pair spaces including all permutations of roles. Avoiding duplicate sites or a progression excludes at most [C(5,2)+3C(5,3)]p³=40p³ further points. None of these equality or progression hyperplanes contains the diagonal space because its normal has four nonzero entries. Finally A=0 excludes at most p³ points and ensures the chosen diagonal has a nonzero dilation. The stated threshold leaves a legal tuple on which the chosen square contributes positively, while every other contributing term has nonnegative coefficient.

## Homogeneous features

**PROVED ON PAPER.** Only b=0 terms remain. The nontrivial slopes satisfy r≠0,1,−1,2,1/2. A homogeneous diagonal has support

    (x, x+t, x+rt, x+u, x+ru),          x,t,u ∈ 𝔽ₚ.          (2)

Its only three-site linear relations valid throughout this space lie on the two triples consisting of the root and one arm. In the parameter plane (t,u) the coefficient vectors of the five sites are (0,0),(1,0),(r,0),(0,1),(0,r). Exactly the two axis triples are collinear. Their common point identifies the root uniquely. Ordering the two nonroot sites of an arm then identifies its ratio up to inversion. Consequently a mixed homogeneous space can equal (2), after any permutation of roles, only when its two slopes both equal r up to inversion. After the initial merging these contributions are again nonnegative squared coefficients.

The diagonal space now has p³ points. Intersections with the other homogeneous spaces and with any coincidence or progression condition have at most p² points each. The latter conditions cannot hold throughout (2): the two axis triples are progression-free by the restriction on r, and all other triples are noncollinear in the parameter plane. The same prime threshold isolates a legal tuple and forces each remaining homogeneous weight to vanish. The converse follows because a rooted polynomial whose bracket is linear has a Boolean-reduced square of degree at most three.

**COMPUTED.** The [exact referee](../work/phase13_rooted_cancellation.py) checks the classification of mixed normals throughout sample prime fields, the homogeneous triple relations, and quintic coefficients of explicit positive-square combinations.

    python work/phase13_rooted_cancellation.py
