# Independent audit of the 52-trapezoid witness

**COMPUTED.** The 52 open trapezoids listed in the Lean area theorem have disjoint interiors and total physical area
\[
\frac{731406180719663307115605995189047}{2468936004617046720000000000000000}
=0.29624347465948624999\ldots .
\]
Exact rational bounds place \(2\sqrt{\log_2(1/\theta)}\) strictly between **2.64963749875300583** and **2.64963749875300584**. The finite witness meets the requested 2.6496375 threshold by slightly more than \(1.24\cdot10^{-9}\). Its area lies about \(1.56\cdot10^{-6}\) below the zero-trim limit. [Lean witness](VariableCutArea.lean) · [Exact limiting area](Exact-area-at-the-variable-cut.md)

The referee reads the 52 rational strip definitions directly from the Lean source. It slices the physical square horizontally at all polygon vertices and proper edge crossings. Between adjacent levels every slice endpoint is affine, so the midpoint width times the band height gives the exact area. Testing the intervals in all 113 bands establishes disjointness of the open interiors, including all 1,326 pairs. A second area calculation uses the signed determinant formula on the vertices of each trapezoid and gives the same fraction.

For inclusion, the referee decodes each physical point into possible tag coordinates and implements the three old predicates, the trimmed strip and its quadratic corner guard, and the full score test with all trim parameters at \(10^{-8}\). It uses the centroid only to identify a candidate piece. For every strip it then asks whether **any** real interior point violates that piece's defining inequalities. All 52 exact real-polynomial queries were unsatisfiable, covering six old, seven tag-10, seven tag-01, and 32 tag-00 trapezoids.

Run `python work/phase23_variable_trapezoid_referee.py` with `z3-solver`. This audit checks geometry, measure, and the numerical coefficient; the Lean height and transfer proofs supply the integer theorem. [Independent referee](../work/phase23_variable_trapezoid_referee.py) · [Replay output](../work/phase23_variable_trapezoid_referee.log)
