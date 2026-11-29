# Adding a narrow vertical layer through a hole in a planar sumset

**PROVED ON PAPER.** Let \(P\subset[0,1)^2\) have a bounded measurable EHPS height with unit squared-distance gain on all modular midpoint rows. If the complement of its torus sumset \(P+P\) contains a positive-area measurable set \(V\) lying in an ordinary coordinate box of side lengths less than \(1/2\), then one can keep the entire product \(P\times(0,1/2)\) and add a second layer of volume \(|V|/6\). The new three-dimensional height is explicit.

The extra footprint is \(Q=\{p:\{2p\}\in V\}\), where braces indicate coordinatewise reduction to \([0,1)\). Use \(I_1=(2/3,5/6)\) for its vertical interval. The stack has volume

\[
\frac{|P|}{2}+\frac{|V|}{6}.
\]

**COMPUTED.** For the published tile with trim \(1/60\), this adds \(19/43200\) without removing any point of its product. The resulting volume is \(12227/86400\), below the limiting product \(7/48\). At trim zero the tile's sumset has no positive-area hole. The criterion for beating \(7/48\) by this construction is \(|V|>3(7/24-|P|)\). [Exact rational checker](../work/phase8_shortened_interval_gluing.py)

## Which mixed rows survive

**PROVED ON PAPER.** Centre the two open vertical intervals at \(1/4\) and \(3/4\), with lengths \(w_0,w_1\in(0,1/2]\). A row with differently coloured endpoints and middle colour \(k\) exists in these vertical intervals exactly when

\[
w_0+w_1+2w_k>1.
\]

Indeed, write each vertical coordinate as its interval centre plus its deviation. The two endpoint deviations minus twice the middle deviation range over the open interval of radius \((w_0+w_1)/2+w_k\) about zero. For a mixed row this difference must be a half-integer. For same-colour endpoints it must be an integer, and the only possibility is zero.

Put \(g(z)=2((z\bmod 1/2)-1/4)^2\). For same-colour endpoints, its height gain equals the ordinary squared vertical distance of the endpoints for every allowed middle. For mixed endpoints, the squared vertical distance minus its gain is at most one. Both statements follow from the exact folded-coordinate formulas for the two full halves and remain valid on subintervals. [Full-half identities](Two-colour-planar-lift.md)

This gives a planar sufficient test for arbitrary widths. Require ordinary squared-distance gain on rows with same-colour endpoints. On mixed-endpoint rows require an extra unit of gain only when the middle colour satisfies the displayed strict inequality. Then the planar height plus \(g\) works on the stack. For equal widths \(w_0=w_1\le1/4\), the test with only same-colour endpoint rows is also necessary. Every allowed vertical middle can then be matched by a positive-length set of endpoint pairs in either single colour, with both folded endpoints close to the folded middle. Taking the essential supremum along each fibre as in the full-half proof yields the required planar inequalities, including repeated endpoints. The same measurable-section convention applies.

## The gluing height

**PROVED ON PAPER.** More generally let \(P,Q\) separately admit bounded planar heights \(H_P,H_Q\) and suppose \(\{2Q\}\cap(P+P)=\varnothing\). This condition also implies \(P\cap Q=\varnothing\). Normalize both heights to be nonnegative and write \(M=\sup H_P\). In the lower half take all of \(P\), and in the upper interval of any width \(0<w_1\le1/6\) take all of \(Q\). Use

\[
h(p,z)=
\begin{cases}
H_P(p)+g(z), &p\in P,\\
2M+3+H_Q(p)+g(z), &p\in Q.
\end{cases}
\]

Rows contained in one colour follow from its planar height and the exact vertical gain. Two endpoints in \(P\) cannot have their middle in \(Q\), by the sumset hypothesis. Mixed endpoints cannot have their middle in \(Q\), since \(1/2+3w_1\le1\). For the remaining two cases the middle is in \(P\) and at least one endpoint is in \(Q\). The planar part of the gain is at least three. This covers the planar squared distance, at most two, and the vertical deficit, at most one. The argument covers coincident endpoints as well. Open intervals are important at equality in the width condition.

**PROVED ON PAPER.** To obtain a planar height for \(Q=\{p:\{2p\}\in V\}\), set

\[
H_Q(p)=\tfrac12\|\{2p\}\|^2.
\]

Write each \(p=(v_p+i_p)/2\) with \(v_p\in V\) and \(i_p\in\{0,1\}^2\). For a modular row \(p+q=2r\) in \(Q\), the vector \(v_p+v_q-2v_r\) is integral. Each coordinate has absolute value less than one by the box hypothesis, hence it vanishes. The parity equation now forces \(i_p=i_q\) componentwise. The height gain is exactly \(\|v_p-v_q\|^2/4=\|p-q\|^2\). Multiplication by two preserves torus Haar measure, so \(|Q|=|V|\). Convexity or connectedness of \(V\) is unnecessary.

**COMPUTED.** For the EHPS tile at \(\varepsilon=1/60\), rational Minkowski addition of the three defining polygons, reduction modulo one and polygon subtraction give two interior hole pieces of areas \(1/14400\) and \(37/14400\). Both lie in \([5/6,1]^2\). Use their open interiors for \(V\), which avoids all possible boundary intersections. The wide footprint has area \(4063/14400\), so the thickness-\(1/6\) extension gives the volume above. All constants are independent of the grid. On a cubic grid of side \(q\), rounding the bounded height down after multiplication by \(2q^2\) keeps positive integer gain for distinct endpoints, since rounding loses strictly less than two. The cap is \(O(q^2)\), an exponent of \(2/3\) in the grid order \(q^3\). [EHPS planar construction](https://arxiv.org/html/2406.12290v1#S4) · [Rational checker](../work/phase8_shortened_interval_gluing.py)

## An example whose planar projection is inadmissible

**PROVED ON PAPER.** Take three horizontal-coordinate intervals of radius \(1/12\) about \(c_i=1/6+i/3\), \(i=0,1,2\), each crossed with \(1/4<y<3/4\). Give the first two strips the narrow upper interval of width \(1/6\), and the third the full lower interval. The projection contains a complete order-three line through the three centres at \(y=1/2\). Summing the three strict midpoint inequalities on that line rules out every admissible planar height on the projection.

In a planar row through these strips the indices satisfy \(i+j=2k\pmod3\). The errors about the three centres have combined magnitude strictly less than \(1/3\), so the modular equation also forces their ordinary midpoint identity. The vertical row condition excludes mixed endpoints, whose planar middle would always be in the narrow colour. For the remaining planar rows use

\[
H(x,y)=2[(x-c_i)^2+(y-1/2)^2]+K_i,\qquad
(K_0,K_1,K_2)=(1/9,1/9,0).
\]

Endpoints within a single strip give exact ordinary squared-distance gain. Two narrow endpoints in different strips have a middle in the wide strip, giving an extra \(2/9\). This covers the difference between the physical and local squared horizontal chord: for \(|d|<1/6\), \((d-1/3)^2-d^2\le2/9\), after ordering the endpoints by strip. Adding \(g\) certifies the three-dimensional stack. Its volume is \(5/72\), compared with \(1/24\) for the wide strip alone. [Arithmetic check](../work/phase8_shortened_interval_gluing.py)
