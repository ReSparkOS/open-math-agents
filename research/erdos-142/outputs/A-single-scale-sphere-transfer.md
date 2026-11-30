# Sending integer addition rows to three Euclidean spheres at one scale

**PROVED ON PAPER.** Let \(A,B,C\) be any three lists of \(n\) distinct integers each, and place any nonnegative weights on their genuine rows \(a+b=c\). Write \(S(n)\) for the largest number of true vector addition rows among three injective \(n\)-site lists, each on a Euclidean sphere. Centers and radii may differ. There is a distribution on injections of **all** original sites to three such spheres in which every original row survives as a true vector sum with probability at least

$$\left(\frac3{32}\right)^2\frac{S(n)}{n^2}.\tag{1}$$

In particular some single model retains that fraction of the total row weight. This does not depend on the input diameter or require the input lists to be caps. The maps use one cyclic indexing followed by two common random shifts. There are no tensor powers in the conversion. The established lower bound for \(S(n)\) makes (1) at least \(\exp[-O(\sqrt{\log n})]\). A specific spherical template can replace an optimal one throughout, with its own number of vector rows in place of \(S(n)\). [Sphere definition, finite extrema, and asymptotic lower construction](Comparing-addition-counts-with-Behrend-spheres.md)

## Optimal retention on one cyclic table

**PROVED ON PAPER.** Let \(D=\mathbb Z/n\), and let \(K(n)\) be the largest number of pairs \((i,j)\in D^2\) satisfying

$$P_i+Q_j=R_{i+j}$$

for sphere lists indexed bijectively by \(D\). These are literal vector equations. Then

$$\tfrac3{32}S(n)\le K(n)\le S(n).\tag{2}$$

The upper bound follows from the definition. For the lower bound pick an optimal sphere template. Its labels can be mapped to three integer lists preserving its vector rows and all within-role distinctions. Indeed choose a generic real linear functional separating the finitely many sites of each role. The resulting scalar solution to the homogeneous row equations can be approximated by a rational solution preserving distinctions, using a rational basis of their kernel. Clear denominators. Apply the cyclic indexing lemma to the integer labels, putting unit weight on the original vector rows. At least \(3/32\) of them admit simultaneous injective role indices respecting addition in \(D\). Restore the original sphere vectors under these indices. [One-factor cyclic indexing lemma](How-many-midpoint-rows-fit-one-group-table.md)

In fact the exact minimax fraction for an arbitrarily weighted *complete cyclic addition table* is \(K(n)/n^2\). Index a maximizing sphere template as in (2). For independent uniform \(s,t\in D\), send the three index roles to \(P_{i+s},Q_{j+t},R_{\ell+s+t}\). For each cyclic row \(\ell=i+j\), its translated endpoint indices are a uniform pair in \(D^2\), so it succeeds with probability exactly \(K(n)/n^2\). This proves the lower bound for every weighting. Uniform weights on all \(n^2\) pairs give the reverse bound for every possible sphere assignment.

Apply the same cyclic indexing lemma to the **source** labels. Each given integer row is a modular row after indexing with probability at least \(3/32\). Independently shift its indices into the spherical template as above. This gives per-row probability at least \((3/32)K(n)/n^2\), hence (1). Distinct labels within each role remain distinct. The weighted conclusion follows by linearity. If a separate simultaneous covering is desired, independent repetitions cover all \(e\ge1\) source rows with positive probability using at most \(\lceil (32/3)^2 (n^2/S(n))(\log e+1)\rceil\) models.

## Where this loses information

**PROVED ON PAPER.** For arbitrary integer input without individual cap assumptions, (1) has the right order up to absolute factors as a function of \(n\). Take both input lists to be \([0,n)\) and use the \(n\) most popular integer sums as the output. The counts rise from 1 to \(n\) and decrease to 1, giving \(\lceil3n^2/4\rceil\) source rows. For any choice of injections to spheres the entire target contains at most \(S(n)\) vector sums. Thus no method can guarantee uniformly more than \(S(n)/\lceil3n^2/4\rceil\) of the unweighted rows on that input.

There is a separate obstruction specifically for the scheme with a fixed spherical target and uniform role shifts. Whatever the source indices are, write \(d=\ell-i-j\) for a particular row. Its chance of becoming a vector sum under the shifts is

$$n^{-2}|\{(a,b):P_a+Q_b=R_{a+b+d}\}|\le S(n)/n^2.$$

This holds even for indices chosen adaptively from progression-free input and even for an indexed target selected after inspecting that input, provided the subsequent shifts are uniform. A uniform **expected** retention guarantee of \(\exp[-o(\sqrt{\log n})]\) in this scheme would therefore itself imply \(S(n)\ge n^2\exp[-o(\sqrt{\log n})]\). Since \(S(n)\le T(n)\) for unrestricted integer cap triples, such a lower bound would contradict every square-root-logarithmic upper bound for the integer \(r_3\) via the rounded-count equivalence. A chosen shift maximizing a specific source's retention need not obey this expectation ceiling. [Integer realization of sphere templates](Comparing-addition-counts-with-Behrend-spheres.md) · [Three-cap addition and rounded counts](Independent-caps-and-rounded-midpoint-scales.md) · [Rounded-count equivalence](Rounded-midpoints-and-the-original-progression-count.md)

For cap inputs the interval example does not apply. The conditional gap between (1) and a cap-sensitive transfer at a smaller exponent remains open. Separate incompatible cap families rule out constant retention in full generality. [Amplifying local incompatibilities](When-small-addition-obstructions-scale.md)

**COMPUTED.** The small verifier checks cospherical binary vectors directly, enumerates all their normalized cyclic labelings, and tests all shifts against weighted cap inputs. Every modular source row has exactly the predicted per-row success count. [Exact checker](../work/phase43_sphere_transfer.py) · [Transcript](../work/phase43_sphere_transfer.log)
