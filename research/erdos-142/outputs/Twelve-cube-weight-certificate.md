# All nested weights fail on the twelve quarter cubes

**PROVED ON PAPER + COMPUTED.** Let \(F\) be the union of the twelve standard quarter cubes with indices listed in the [finite witness](../work/phase8_two_piece_quarter.py). Each cube is \(\prod_{\ell=1}^3[i_\ell/4,(i_\ell+1)/4)\). Let \(S\subset F\) be any measurable set with height

\[
h(x,y,z)=A(x+y+z)^2+A'(x+y)^2+B(x\bmod \tfrac12)^2,\qquad A,A',B\ge0.
\]

Suppose the height gain on every modular midpoint row with distinct endpoints is strictly positive. Then \(\mu(S)\le 5/32\), below the three-dimensional EHPS record threshold \((7/24)^{3/2}\). If \(A\ge\max(A',B)\), then \(\mu(S)\le37/256<7/48\), below the limiting volume of the planar construction times a semicircle. The same conclusions apply to the unit squared-distance inequality. The shape inside the twelve cubes is arbitrary. The bound concerns this placement and this height family. A separate [geometric argument](Centered-boxes-in-the-twelve-cells.md) covers centered rectangular boxes with arbitrary heights.

## Certificate

**PROVED ON PAPER.** For a grid side \(q\) divisible by four, sample \((i+u)/q\) for \(i\in\{0,\ldots,q-1\}^3\) with a common offset \(u\in[0,1)^3\). Exactly \(12(q/4)^3\) sites fall in \(F\). Three indices \(i,j,k\) with \(i+k=2j\bmod q\) give a modular row at every offset. If their endpoints are distinct and their height gain is nonpositive throughout the offset cube, one of these sites must be omitted. A list of disjoint rows gives a lower bound on the number omitted. For each fixed coefficient choice the same list works for every offset. Averaging the number selected over uniform offsets equals \(q^3\mu(S)\).

**PROVED ON PAPER.** Coefficients may be normalized up to positive scaling because the certificate only uses the sign of the gain. Write

\[
(A,A',B)=(rs,1-r,r(1-s)),\qquad 0\le r,s\le1
\]

after division by \(A+A'+B\). Every normalized triple occurs, including \(A'=1\). The all-zero height fails every row used by the certificate as well. In any single sampled cell each quadratic term is the square of an affine function of the common offset. Its quadratic offset terms cancel in the midpoint difference. The gain is thus affine in the offset at fixed weights and affine in each of \(r,s\) separately at fixed offset. Its maximum on a rectangular parameter and offset box is attained at a corner. At the right face of a sampled cell the checker uses the one-sided polynomial value, which bounds the interior even at a fold.

**COMPUTED.** The certificate partitions the coefficient square into 22 dyadic rectangles. On 18 rectangles a side-eight grid has 16 disjoint forbidden rows among 96 sites. On the other four a side-twelve grid has 54 such rows among 324 sites. Each bound gives the same density, \(80/512=270/1728=5/32\). Squaring gives \((7/24)^3-(5/32)^2=11/27648>0\).

**COMPUTED.** In the dominant-total-sum case the two possible orders \(A\ge A'\ge B\) and \(A\ge B\ge A'\) each have 22 disjoint forbidden rows on the side-eight grid. Each cone is spanned by three elementary rays listed in the checker, and the gain is linear in their weights. The bound is \(74/512=37/256\), with \(7/48-37/256=1/768\).

The [certificate generator](../work/phase8_generate_weight_cover.py) expands the affine gains and packs violating rows. The [independent verifier](../work/phase8_verify_weight_cover.py) rebuilds the sites from the twelve physical cubes, checks the parameter cover and disjointness, and evaluates the original squared heights at every corner. It reads the [integer certificate](../work/phase8_weight_cover.json). Both programs use standard Python. Run from the research directory with assertions enabled.

~~~sh
python work/phase8_verify_weight_cover.py
~~~

The verifier checks 16,128 raw inequalities for the full parameter square and 1,056 for the two dominant cones. To reproduce the row selection itself, run the generator and then the verifier.
