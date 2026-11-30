# How six or eight genuine sums force an integer progression

**PROVED ON PAPER.** Suppose three injective lists \(X_i,Y_j,Z_k\) of integers are indexed modulo an odd prime \(p\). A marked cell \((i,j)\) asserts \(X_i+Y_j=Z_{i+j}\), with the subscript computed modulo \(p\). For a fixed nonzero step \(h\) give each role one vertex per start index, representing \(X_{i+h}-X_i\), \(Y_{j+h}-Y_j\), or \(Z_{k+h}-Z_k\). Two true equations sharing one of their three labels imply an equality of the differences in the other two roles, when the index steps match. Join the corresponding vertices. A connected component carries a single integer value. If it contains starts \(i,i+h\) in the same role, it forces a proper progression. More generally two adjacent equally long blocks along that role with identical component multiplicities force a progression by summing increments, whenever the three indices are distinct.

**COMPUTED and LEAN-CHECKED** (integer implications). The following six cells modulo 11 force \(X_3+X_5=2X_4\):

\[
 (3,10),(4,10),(10,3),(10,4),(4,4),(5,3).
\]

The first pair equates the unit difference starting at \(X_3\) with the one at \(Z_2\). The next pair identifies it with the difference at \(Y_3\), and the final pair identifies it with the difference at \(X_4\). Removing any single cell makes a realization with progression-free injective integer labels possible. Thus any test confined to four equations misses this example.

**COMPUTED and LEAN-CHECKED** (integer implications). These eight cells modulo 7 force \(X_2+X_3=2X_6\):

\[
 (0,2),(0,4),(2,0),(3,2),(4,0),(4,6),(6,4),(6,6).
\]

The transposed cells at \((0,2),(0,4),(4,6)\) and their transposes force \(X_i-Y_i\) to have one common value for \(i=0,2,4,6\). The two cells \((3,2),(6,6)\) then give the claimed progression. Every one-row deletion again admits injective progression-free labels. No fixed-step difference graph in this example identifies two adjacent starts of one role. The mixed-step equalities explain the additional restriction. [Lean source](PropagatedAdditionRows.lean) · [Axiom reports](../work/phase44_propagated_lean.log)

**PROVED ON PAPER.** Both examples occur inside tables avoiding the repeated-diagonal rectangle in all three role orientations. For \(B\subseteq\mathbb F_p\), \(p>3\), with no proper four-term progression, mark the cells for which \(i+2j\) and \(2i+j\) both lie in \(B\). The two linear forms are independent, so exactly \(|B|^2\) cells are marked. For the three elementary rhombus directions \((1,0),(0,1),(1,-1)\), at least one of the two forms sends each equal-step rhombus on any two of these directions to a four-term progression. Indeed its two increments are in ratio \(2\), \(-2\), or their reciprocals. Thus the four cells cannot all be present. The checker gives \(B=\{0,1,2,4\}\) at 7 and \(B=\{0,1,2,4,5,7\}\) at 11. [Referee and exact minimality checks](../work/phase44_propagated_differences.py) · [Transcript](../work/phase44_propagated_differences.log) · [Three orientations and the four-term obstruction](Three-orientation-tests-on-addition-tables.md)

The graph test and minimality checks are computations. Deletion-minimality uses the exact rational row-span criterion: absence of a forced coincidence or progression lets a generic rational assignment avoid all finitely many forbidden hyperplanes, and scaling it gives integer labels. The preserved inequalities require no order assumption on the indices. [Integer realization criterion](Counting-addition-rows-by-the-equations-they-force.md)
