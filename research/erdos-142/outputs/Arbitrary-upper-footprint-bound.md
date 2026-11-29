# An upper bound for adding a layer of width one sixth

**PROVED ON PAPER + COMPUTED.** Let \(P\) be any measurable subset of the limiting EHPS tile and \(Q\) any measurable planar height-admissible set. Suppose \((P+P)\cap 2Q=\varnothing\) on the two-torus. Then

\[
\frac{|P|}{2}+\frac{|Q|}{6}\le\frac{509}{3456}<(7/24)^{3/2}.
\]

This bound permits arbitrary measurable choices of \(Q\), including patches outside a single box and partially occupied half-period fibres. Its conclusion applies to the height construction with the stated widths. The wider layers in the three-lift construction have a different volume objective. [Positive planar construction](Three-lift-planar-lower-bound.md)

**PROVED ON PAPER.** On a common translation of the side-12 grid, \(|P_{\rm grid}|\) and \(|Q_{\rm grid}|\) denote counts. Two sites of \(P\) cannot sum to twice any site in \(Q\), even when the two sites coincide. In a coset of the order-three subgroup, \(Q\) cannot contain a three-point line. Summing its three midpoint inequalities would give a strictly positive height gain with sum zero. Nor can \(Q\) contain a whole cyclic line of order four. At the highest point on that line its two distinct neighbours would violate the strict inequality.

The grid phase in coordinates measured in twelfths is \((u,v)\in(0,1)^2\). The axis-aligned tile bounds are in grid units, as are the bounds on \(x+y\) and \(2x+y\). Away from grid boundaries only the floors of \(u+v\) and \(2u+v\) matter. The four pairs \((0,0),(0,1),(1,1),(1,2)\) each occur on area \(1/4\), by elementary triangular slicing. The samples \((1,2)/10,(6,1)/10,(4,8)/10,(8,7)/10\) represent them. Common translation cancels from the row equations.

**COMPUTED.** Maximizing \(3|P_{\rm grid}|+|Q_{\rm grid}|\) under these necessary conditions gives the values below. Finite optima refer to the indicated relaxations.

| Chamber | Tile sites | Using order-three lines | Using order-three and order-four lines |
| --- | ---: | ---: | ---: |
| \((0,0)\) | 41 | 127 | 125 |
| \((0,1)\) | 42 | 128 | 128 |
| \((1,1)\) | 42 | 128 | 127 |
| \((1,2)\) | 43 | 129 | 129 |

**PROVED ON PAPER.** By averaging all grid translations each measurable set contributes exactly 144 times its area. Summing the last column, dividing by four, then by \(6\cdot144\), gives the stated bound.

**COMPUTED.** Run the two CP-SAT programs with Python and OR-Tools. They require an optimal solver status and check a maximizing witness. For the third column an additional meet-in-the-middle enumeration with NumPy reproduces the four optima: it enumerates the subsets of old points in each parity class, computes their absent sums, and bounds each nine-point slice of possible upper points by its exact line-free maximum. Its independently verified continuum bound is \(4/27\). [Side-12 integer program](../work/phase9_joint_q12_mip.py) · [Order-four refinement](../work/phase9_joint_q12_order4.py) · [Independent enumeration](../work/phase9_free_upper.py)
