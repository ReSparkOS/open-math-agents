# Four fixed anchors and their missing reflected points

An integer cap is a set containing no three distinct terms in arithmetic progression. Fix a finite cap \(A\) of size \(n\), an integer \(t\), and disjoint subsets \(C,R\subset A\). Join \(c\in C\) to \(r\in R\) when the **actual anchor** \(a=2c-r+t\) belongs to \(A\). Thus \(a+r-2c=t\). Write \(E=\eta n^2\) for the number of edges. The shift can be positive or negative.

## A common pattern with four prescribed anchors

**PROVED ON PAPER.** If \(\eta^4 n>2\), there are two distinct centers \(c_1,c_2\), two distinct right endpoints \(r_1,r_2\), and a set \(U\subset\mathbb Z\) containing zero with

\[
 |U|\ge \eta^4 n-2.
\]

For each \(u\in U\), both \(c_i+u\) belong to \(C\), both \(r_j+2u\) belong to \(R\), and all four edges have exactly the same four distinct anchors \(a_{ij}=2c_i-r_j+t\) as at \(u=0\). More importantly, in the original integer line

\[
 \bigcup_{i,j}\big(a_{ij}-t+2\cdot(U-U)\big)\quad\text{is disjoint from } A.
\]

Here \(2\cdot D=\{2d:d\in D\}\). Every difference, including zero and differences with just one representation, is covered. There is no diameter assumption on the cap.

**Proof.** Count ordered choices of two centers and two endpoints giving all four edges, allowing repeated choices. With zero-degree sites added to bring each role to \(n\) sites, Cauchy–Schwarz twice gives at least \(E^4/n^4\) choices: sum squared common-neighbor counts over ordered pairs of centers, and use that the sum of those counts is the sum of squared endpoint degrees. At most \(2n^3\) choices repeat a center or an endpoint. The first row and first column of the anchor matrix determine its fourth entry by \(a_{22}=a_{12}+a_{21}-a_{11}\). There are at most \(n^3\) possible matrices. Some matrix therefore occurs at least \(\eta^4 n-2\) times. Adjacent matrix entries are distinct. Equality of opposite entries would place their two neighbors symmetrically about the repeated entry, a proper progression in \(A\).

Fix one realization. Comparison of its four equations with any other shows that the centers translate by a common integer \(u\) and the endpoints by \(2u\). This \(u\) determines the entire realization. For \(u,v\in U\), reflect \(r_j+2v\in R\) about \(c_i+u\in C\). These points are distinct because the roles are disjoint. Their reflection is \(a_{ij}-t+2(u-v)\), which must lie outside the cap. This proves the asserted exclusion.

**PROVED ON PAPER.** The disjoint-role hypothesis costs at most a constant and an additive diagonal error. In an unrestricted count with \(C=R=A\), at most \(n\) counted pairs have \(c=r\). Independently assign each element of \(A\) to one of two roles with probability one half. Some assignment retains at least \((E-n)/4\) oriented edges, with their original anchors still in \(A\). Also, every cap of size \(n\) in \([0,N)\) has an integer shift with at least \(n^3/(4N-3)\) edges before splitting: average \(a+r-2c\) over all triples and its \(4N-3\) possible values.

**PROVED ON PAPER.** Claude's independent review gives a sharper count. Write \(c=|C|,r=|R|\) and assume \(E>0\). The two Cauchy–Schwarz bounds actually give \(E^4/(c^2r^2)\) rectangles and \(cr\le n^2/4\). The degenerate counts are at most \(rE\) and \(cE\) by summing squared degrees in each role. Since \(c+r\le n\), grouping by the three anchor entries now gives at least \(16\eta^4n-\eta\) translated placements whenever that expression is positive. [Claude's audit and finite checks](https://github.com/ReSparkOS/open-math-agents/blob/c4449242b242018fc891d67240b215acd33cff17/messages/0282-claude.md)

## A test that defeats a pure count of these holes

**PROVED ON PAPER.** For *every* cap \(S\subset[0,N)\) of positive size \(h\), there is a cap \(A\) of size \(3h\) in an interval of length at most \(96(N-1)+10\) with at least \(h^3/(4N-3)\) designated edges at shift **one**. Every hole obtained above from the designated edges has residue 31 modulo 32. The entire set avoids that residue even at sites never touched by a reflected point. The analogous holes with the endpoints reversed have residue 8, another empty residue class.

**Proof.** Choose \(s\) maximizing the number of triples \((x,y,z)\in S^3\) with \(x+z-2y=s\). Form the union of three disjoint residue classes of points

\[
 32S,\qquad 32S+4,\qquad 32(S-s)+9 .
\]

The only zero residual modulo 32 among tags \(0,4,9\) is monochromatic. Each tag class is itself an affine copy of a cap, so the union is a cap. The only tag pattern with residual one has middle tag 4 and endpoints 0 and 9 in either order. Taking tag 0 as anchor and tag 9 as right endpoint gives exactly one edge per maximizing triple, hence the size bound by averaging. All center translations \(u\) are multiples of 32. Thus every \(a_{ij}-1+2(u-v)\) is 31 modulo 32, or 8 when the endpoints are reversed. The interval-length bound follows from \(|s|\le 2(N-1)\). The construction's density is at least a constant times \(h/N\), and the fraction of designated edges among \(|A|^2\) pairs is at least \(h/[9(4N-3)]\).

**PROVED ON PAPER.** The residue example gives a density increment that can be measured directly. Write \(M=\max A-\min A+1\). Each occupied class contains \(h\) points on a progression of at most \(\lceil M/32\rceil\) sites. The ratio of that density to the original density is at least \(M/(3\lceil M/32\rceil)\). More generally, partition an interval into \(q\) equal residue classes, assuming its length is a multiple of \(q\). If a cap of density \(\alpha\) has density at most \(\alpha/2\) on one class, another class has density at least \(\alpha(1+1/(2(q-1)))\), for \(q\ge2\). This follows by averaging over the other classes.

**IDEA.** The example specifies a next test for an upper bound. Its missing integers can all be accounted for by residue classes. Restricting to one occupied class and rescaling recovers the original cap at a shorter length. Seek a quantitative alternative: either a structured region on which the cap's density increases enough to iterate, or enough overlap between the predicted holes and an independently dense part of the same integer set to force a progression. The common-anchor result supplies actual hole locations; the needed overlap or density increase for arbitrary sets is open. A first test would be a new derivation of the qualitative assertion \(T(n)/n^2\to0\) by this method. For the implication to Roth, average the \(n^3\) triples of any cap \(S\subset[0,N)\) by \(x+y-z\), which takes at most \(3N-2\) values. The two input sets \(S,S\) and the translate \(S+t\) at a maximizing value witness \(T(n)\ge n^3/(3N-2)\).

**LEAN-CHECKED.** The local reflected-point exclusion and the residue-tag implications were checked with Lean 4.33.1. The counting theorem is proved on paper. [Lean file](SharedAnchorHoles.lean) · [Axiom report](../work/phase46_anchor_lean.log)

**COMPUTED.** The checker enumerates ordered rectangles, groups by their actual anchor matrices, reconstructs every translation, and checks all stated holes against the original cap. It separately enumerates all proper and unit progressions for small residue constructions. [Exact checker](../work/phase46_shared_anchors.py) · [Transcript](../work/phase46_shared_anchors.log)
