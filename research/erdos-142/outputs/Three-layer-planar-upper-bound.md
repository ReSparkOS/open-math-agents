# An unrestricted planar area bound of 8/21

**PROVED ON PAPER + COMPUTED.** Let \(S\subset(\mathbb R/\mathbb Z)^2\) be measurable, with a real height satisfying \(h(x)+h(z)>2h(y)\) whenever \(x+z=2y\) and \(x\ne z\) in \(S\). Then

\[
|S|\ \le\ \frac{56}{147}=\frac8{21}.
\]

The argument places no regularity or bound on the height. It also applies to the quantitative EHPS inequality. The [previous single-layer bound](Torus-height-and-slices.md) is \(19/49=57/147\); the three-layer test lowers the upper bound by \(1/147\). Together with the published construction, the interval for the planar supremum is now \([7/24,8/21]\). The new result is an upper bound on the finite capacity. Attainment of 56 sites in the finite group is a separate question.

**PROVED ON PAPER.** The finite subgroup with coordinates \(i/7\) and \(j/21\) has 147 elements and is isomorphic to \(G=(\mathbb Z/7)^2\times\mathbb Z/3\) by the Chinese remainder theorem. Every translate inherits the midpoint condition under the affine parametrization. Integrating its number of points in \(S\) over translations gives \(147|S|\). It therefore suffices to exclude 57 points in \(G\). Its three \(\mathbb Z/3\) layers individually have at most 19 sites by the seven-square theorem. Equality at 57 forces 19 sites in every layer.

## The catalogue in one layer

**PROVED ON PAPER.** In an odd-order group, call a site exposed if it is not the midpoint of two distinct remaining sites. A finite set admits a height if and only if repeated removal of exposed sites empties it. Each highest point is exposed. Conversely, if a site is removed at stage \(r\), assign height \(3^{L-1-r}\), where \(L\) is the number of stages. Every strict row has an endpoint in an earlier stage. A nonempty remainder contains a strict midpoint row at every site, contradicting a highest site.

Normalize the highest two sites of an admissible 19-point layer to \(0,(1,0)\) by an affine automorphism, breaking ties in any order. Take the highest off their line to \((0,1)\) by completing this affine frame. A line has at most four sites by the circle bound; an off-line site exists. Off-line pairs must avoid reflection about each of these three centers, except pairs with identical endpoints. On the line itself, the selected sites have no distinct pair reflecting about zero, and, after deleting zero, no pair reflecting about \((1,0)\). Enumerate subsets meeting these necessary tests, then apply the exact peeling check. This exhausts every possible affine orbit. For deduplication, minimize the mask over all frames consisting of an exposed first site, an exposed second site after removing the first and any selected third site off their line. This invariant produces the same minimum on precisely the same affine orbit.

**COMPUTED.** The enumeration checked 2,971,692 normalized candidates, of which 246 passed. They form 89 affine orbits, giving 8,742,384 labeled masks. The catalog contains 217,728 labeled masks with zero exposed. Of the 89 representatives, 69 have one possible first site and 20 have two. [Orbit search](../work/phase7_seven_intersections.cpp) · [Representatives and exposed sites](../work/phase7_seven_orbits.txt)

## The two highest sites in the three-layer group

**PROVED ON PAPER.** Translate a highest site to zero in layer \(A\). Call the other layers \(B,C\). For each coordinate \(a\) in layer \(A\), the cross-layer endpoint condition is \(b+c=2a\). No pair in \(B,C\) may have middle zero, so \(B\cap(-C)=\varnothing\). Apply one common linear change of the two mod-seven coordinates, writing \(B=B_0+t\), where \(B_0\) is a catalogue representative. Write \(C=-D-t\); then \(D\) is a labeled 19-site mask disjoint from \(B_0\). Every original triple is represented in this parameterization. The opposing \(t\)'s are a description of these pairs, not an additional symmetry presumed for the triple.

For each such pair, compute

\[
H=\{a:B_0\cap(2a+D)=\varnothing\}.
\]

**COMPUTED.** Across every representative \(B_0\) and every labeled mask \(D\), exactly 50 disjoint pairs occur. In all 50 cases \(H=\{0\}\). [Opposite-pair list](../work/phase7_seven_opposites.txt)

**PROVED ON PAPER.** After removing the first site from \(A\), no further site in \(A\) can be exposed while \(B,C\) remain intact, because each has cross-layer endpoints whenever \(a\notin H\). By interchanging layers \(B,C\) if needed, using the tag automorphism \(k\mapsto-k\), the next site can be taken as \(b=b_0+t\) in \(B\). The coordinate \(b_0\) must be internally exposed in \(B_0\). The cross-layer rows at \(b\) require

\[
(A\setminus\{0\})\ \cap\ (2b-C)=\varnothing,\qquad
2b-C=D+2b_0+3t .
\]

Enumerate the 49 possible \(t\)'s, all internally exposed \(b_0\), and the complete catalogue of masks \(A\) with zero internally exposed. For each triple passing this last disjointness test, perform the three-layer peeling test. The proof permits other sites to be tied in height or simultaneously exposed.

**COMPUTED.** Of 682,795,008 last disjointness tests, exactly 2,307 triples pass. All 2,307 contain a forbidden nonempty core. An independent coordinate checker reconstructs each midpoint by taking the inverse of 2 modulo 7 in the plane and modulo 3 in the tag. In 2,270 cases the remaining core has 55 sites; in 37 it has 54. Thus every 57-site candidate fails. [Three-layer search](../work/phase7_three_layers.cpp) · [Screened triples](../work/phase7_three_candidates.txt) · [Independent core referee](../work/phase7_three_referee.py)

**COMPUTED.** Two disjoint 19-point layers do exist; the [two-mask certificate](../work/phase7_seven_pair_referee.py) checks integer heights on both. The incompatible rows in the final proof involve a third layer.

## Reproduction

Run from the research/erdos-142 directory with a C++17 compiler supporting the GCC/Clang bit-count builtins and with Python 3. The first group reconstructs the catalogue and the finite obstructions.

~~~sh
g++ -O3 -std=c++17 work/phase7_seven_intersections.cpp -o /tmp/seven
/tmp/seven --classify work/phase7_seven_orbits.txt
g++ -O3 -std=c++17 work/phase7_three_layers.cpp -o /tmp/three
/tmp/three work/phase7_seven_orbits.txt work/phase7_seven_opposites.txt work/phase7_three_candidates.txt
python work/phase7_three_referee.py
python work/phase7_seven_pair_referee.py
~~~

**COMPUTED.** A separate catalogue referee fixes only the two highest sites. Of 117,265,386 possible tails under their reflection constraints, 5,460 are admissible. These agree exactly with the full affine images of the 89 representatives under the same normalization. A second three-layer search enumerates 19-site sets inside prescribed domains, reconstructs the 50 disjoint pairs and all 2,307 triples, and compares the results entry by entry. [Catalogue referee](../work/phase7_seven_catalogue_referee.cpp) · [Three-layer referee](../work/phase7_three_layers_referee.cpp)

~~~sh
g++ -O3 -std=c++17 work/phase7_seven_catalogue_referee.cpp -o /tmp/check-seven
/tmp/check-seven work/phase7_seven_orbits.txt
g++ -O3 -std=c++17 work/phase7_three_layers_referee.cpp -o /tmp/check-three
/tmp/check-three work/phase7_seven_orbits.txt work/phase7_seven_opposites.txt work/phase7_three_candidates.txt
~~~
