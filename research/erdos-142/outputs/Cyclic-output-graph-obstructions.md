# Full progression-free graphs with three or five output values

**PROVED ON PAPER using the finite checks below.** Let G be a finite abelian group of odd order. The table lists precisely the groups for which some map f from G to the indicated prime field has a graph containing no proper three-term arithmetic progression. Write Cₘ for the cyclic group of order m.

| Output | Input groups admitting a full graph |
| --- | --- |
| F₃ | trivial group, C₃, C₃² |
| F₅ | trivial group, C₃, C₃², C₅, C₅², C₇, C₁₇ |

For a cyclic input of odd order coprime to five, the maximum order is **17**. All graphs attaining it are affine output transforms of translates of one multiplicative character. The classification concerns full graphs with a fixed output field. Its proof gives no asymptotic bound for the integer problem.

## Interval bounds and cyclic checks

**PROVED ON PAPER.** For a map on consecutive integers, put gᵢ=f(i+1)−f(i). Three input positions at gap d give a graph progression exactly when the two adjacent length-d blocks of g have equal sums modulo the output prime. Au, Robertson and Shallit call these *congruential squares*. Their Section 5 gives longest avoiding words of lengths 7 and 33 modulo 3 and 5, respectively. Therefore the corresponding longest intervals of input positions have lengths 8 and 34. [Au, Robertson and Shallit, *Van der Waerden’s theorem and avoidability in words*](https://math.colgate.edu/~integers/l7/l7.pdf)

**COMPUTED.** Two independent enumerations reproduce those interval bounds and impose the cyclic boundary conditions. For even q, the two conventions below differ precisely at step q/2. A proper progression has three distinct input positions.

| Output | Orders q admitting a cyclic graph free of proper progressions | Orders q admitting a cyclic graph free of every nonconstant progression |
| --- | --- | --- |
| F₃ | 1, 2, 3, 4, 6, 8 | 1, 2, 3, 4 |
| F₅ | 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 20, 24, 34 | 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 17 |

The C++ enumeration fixes f(0)=f(1)=0 and f(2)=1, appends every allowed point, then restores every slope before testing cyclic rows. These normalizations use an affine function of the integer index and a nonzero output scaling. The independent Python enumeration grows the differences directly, forbids adjacent equal-sum blocks, then adds the missing boundary letter. Subtracting a constant from every difference preserves the block conditions. The checker tests all constants that make the differences sum to zero around the cycle and integrates them to recover each normalized map. Any longer candidate would restrict to an ordinary interval exceeding the previously checked bound. [Difference-word checker](../work/phase32_cyclic_referee.py) · [Transcript](../work/phase32_cyclic_referee.log) · [Point-by-point checker](../work/phase32_cyclic.cpp) · [Mod 3 output](../work/phase32_cyclic3.log) · [Mod 5 output](../work/phase32_cyclic5.log)

## The extremizer on seventeen sites

**PROVED ON PAPER.** Define χ(0)=0 and χ(3ᵏ mod 17)=3ᵏ mod 5. The base 3 generates the two multiplicative groups and 4 divides 16, so χ is well defined, multiplicative and even. At centers t=0,…,8 the unit-step differences χ(t−1)+χ(t+1)−2χ(t), read in F₅, are respectively

    2  2  1  4  4  2  1  2  3

Evenness supplies all remaining centers. Scaling by any nonzero input step multiplies the difference by the nonzero character of that step, so the graph is progression-free.

**COMPUTED.** Normalize a cyclic map by f(0)=0 and f(0)+f(2)−2f(1)=1. There are exactly 17 normalized solutions, all normalized translates of χ. This gives 340 labeled maps before dividing by affine output transformations. There is an interval consequence as well. At every length 28 through 34, every avoiding interval map has the form Aχ((j+s) mod 17)+Bj+C with A nonzero. For each length the checker compares every normalized interval word to the explicit orbit as a set. [Enumeration and orbit verification](../work/phase32_cyclic_referee.py)

**PROVED ON PAPER using the line classification.** No map F₁₇²→F₅ has a progression-free full graph. On every affine line the sizes of its five color classes would be 1,4,4,4,4. Fix one color S and a point P of the plane. The sum of the sizes of S on the 18 lines through P is |S|+17·1_S(P). Every line contributes 1 modulo 3, so this quantity is constant modulo 3. Taking P in S and outside S contradicts 17≠0 modulo 3. Both kinds of points exist already on any one line.

## The seven-site obstruction

**COMPUTED.** The word 0010112 gives a map C₇→F₅ with progression-free graph. Among all 5⁷ labeled functions exactly 1,120 work. Affine permutations of the input and affine changes of output give two orbits, of sizes 280 and 840. On F₇² even the 28-site strip consisting of four full consecutive parallel rows cannot be the domain of a progression-free graph. Fix a representative on its first row. There are 2,240 two-row extensions across both representatives and 175 three-row extensions. Exhausting all possibilities on a fourth row leaves zero.

The checker treats every complete horizontal row as one of the 1,120 line words. When it adds a row, it considers every proper progression in the layer indices contained in the assigned rows. For each point on the new layer all seven inclinations supply forbidden output values from the two earlier layers. This exhausts every nonhorizontal row because its nonzero vertical increment is invertible. The normalization on the first layer extends to an affine transformation of the strip. [Seven-plane checker](../work/phase32_cyclic_plane.py) · [Transcript](../work/phase32_cyclic_plane.log)

**PROVED ON PAPER using the finite check.** Any partial graph on F₇ⁿ, n≥2, avoiding proper progressions has domain density at most 44/49. The holes in each plane must meet every affine image of the four-layer strip. There are 168 images. A hitting set must span the plane, since a set on one line misses a strip parallel to that line. Normalize three noncollinear holes to (0,0), (1,0), (0,1). The checker exhausts every possible fourth hole and finds an untouched strip in every case. Five holes suffice to hit all strips, as witnessed by adding (3,0) and (0,3). This proves sharpness for the strip hitting number. Whether a 44-site graph exists is a separate question. Partitioning higher-dimensional space into planes gives the stated density bound. [Exact hitting check](../work/phase32_cyclic_plane.py)

## Proof of the group classification

**PROVED ON PAPER.** For output F₃ a graph progression occurs exactly when the three output colors are all equal or all distinct. Thus each proper row must have exactly two equal colors. Write N=|G| and nᵢ for the color-class sizes. Across all N² ordered input progressions, each pair of positions takes every ordered pair of input values exactly once, since doubling is invertible. Every constant row contributes three agreeing position pairs and every other row contributes one. Consequently 3∑nᵢ²=N²+2N. With at most two nonempty colors, Cauchy's inequality gives N≤4.

For three nonempty colors apply Theorem 3 of Montejano and Serra. After translating the input, one color lies in a proper subgroup H and the two exterior color sets are unions of H-cosets, each invariant under negation and doubling. If H is nontrivial, a whole exterior coset is monochromatic and contains a proper progression. Thus H is trivial and one class is a singleton. For any x of order other than 1 or 3 the proper progression (−2x,x,4x) would be monochromatic. Hence G has exponent three. From the singleton and the pair count, 3(1+(N−1)²/2)≤N²+2N, giving N≤9. The function x²+y² and its one-variable restriction give the two nontrivial examples. [Montejano and Serra, *Rainbow-free 3-colorings of abelian groups*, Theorem 3](https://arxiv.org/pdf/1104.0194)

For output F₅, restrict to each cyclic subgroup. Its order must be 1,3,5,7 or 17. An abelian group with that property is an elementary abelian group for one of the four primes, since elements of coprime orders would generate an element of composite order. The plane obstructions above settle characteristics seven and seventeen.

For input characteristic three, all three points on an input line can serve as its middle. Each triple of distinct elements of F₅ is an arithmetic progression in some order. Indeed F₅ has ten unordered progressions and a triple with two distinct middles would have 3 times their difference equal to zero. Thus a good graph on a full ternary domain requires every line to use exactly two colors. On any ternary three-dimensional slice the pair count above would force one color to occupy at least (27+2)/3>9 points, whereas a line-free set in F₃³ has at most 9 points. Alternatively the accompanying partial-domain theorem bounds the entire domain by 19 points on that slice. For dimensions one and two, an injective relabeling into F₅ of the three output symbols of x²+y² retains exactly two colors per line. [Ternary partial-domain theorem](Two-colored-lines-in-the-ternary-cube.md)

For input characteristic five, every progression-free scalar graph in dimension at least two is an affine perturbation of an anisotropic quadratic form. Thus dimension is at most two, and x²−2y² realizes dimension two since 2 is a nonsquare modulo five. This also supplies the one-dimensional example by restriction. [Quadratic characterization in characteristic five](Quartic-graphs-over-prime-fields.md)

Run both Python checkers from the repository root. They use only the standard library.

    python work/phase32_cyclic_referee.py
    python work/phase32_cyclic_plane.py
