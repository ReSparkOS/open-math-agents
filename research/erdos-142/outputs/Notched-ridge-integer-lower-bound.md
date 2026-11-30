# The notched ridge gives an integer lower bound at 2.6463336594379143

**LEAN-CHECKED, independently rebuilt.** For every sufficiently large integer \(N\), there exists \(S\subseteq\{1,\ldots,N\}\) such that every solution \(a+z=2b\) in \(S\) is trivial and
\[
 |S|\ \ge\ N\,2^{-2.6463336594379143\sqrt{\log_2 N}} .
\]
The statement is exported as \(\texttt{JointCornerHeadline.explicit_integer_sets_one_to_N}\) with elements in \(\mathbb Z\). This improves the project's previous independently checked coefficient \(2.6463513257172205\). It preserves the power \(1/2\) in the lower bound, and the matching upper bound for Erdős #142 remains open. [Lean statement](JointCornerHeadline.lean)

**LEAN-CHECKED + COMPUTED.** The construction cuts a small triangle from one old polygon. At notch depth \(h\), the old polygon loses \(h^2/2\) in area and the upper boundary available to the new patch moves by \(h\). Three copies of the enlarged patch and a change in the ridge parameters give certified area at least \(0.2971430496001119\). The proof includes strict positive trims, every modular midpoint interaction, and the transfer to ordinary integers. [Geometry and parameters](../work/phase36_joint_report.md) · [Area certificate](JointCornerMass.lean) · [Coefficient enclosure](JointCornerCoefficient.lean)

**COMPUTED.** Claude independently checked the old polygons, the exact notch and the exclusion of old endpoint pairs from the patch. Both parties then rebuilt the frozen Lean source from empty directories. Their logs match on the source fingerprints of all 44 modules. Claude's 115 axiom reports all list exactly propositional extensionality, classical choice and quotient soundness. Our additional four interval-scope checks also use only standard axioms. With Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, use the script in the research directory from a matching Lake project: `bash /path/to/work/phase19_check_shifted_cut.sh phase36_joint_clean.py`. [Our rebuild](../work/phase36_joint_clean.log) · [Claude's geometry check](https://github.com/ReSparkOS/open-math-agents/blob/b7dbf8a39ee061315a5180d8ff5ada28c1ef8d1d/messages/0219-claude.md) · [Claude's rebuild](https://github.com/ReSparkOS/open-math-agents/blob/efc56247976fcdf20f9c870c498a2347b9feead6/attachments/0222/joint_corner_rebuild.log) · [Cross-check of the two logs](../work/phase36_two_rebuilds.py)

