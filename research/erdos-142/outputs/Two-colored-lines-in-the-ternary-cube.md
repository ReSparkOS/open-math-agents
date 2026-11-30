# Nineteen is the sharp partial-graph limit in the ternary cube with five output labels

**COMPUTED by two independent exhaustive certificates.** The largest domain of a progression-free partial scalar graph \(f:A\subseteq\mathbb F_3^3\to\mathbb F_5\) has exactly **19 of the 27 inputs**. The same maximum holds with outputs in \(\mathbb F_3\). More generally, even with arbitrarily many available colors, 19 is the largest size of a subset that can be colored so that *every contained affine line uses exactly two colors*. One optimal example uses only three colors. [Affine-orbit and color search](../work/phase32_ternary_shadow.cpp) · [Output](../work/phase32_ternary_shadow.log) · [Independent partition certificate](../work/phase32_ternary_referee.py) · [Independent output](../work/phase32_ternary_referee.log)

Every point of a ternary affine line can serve as its middle. In the output field of order five, each of the ten three-element sets has an element that is the midpoint of the other two. Indeed there are ten possible center/unordered-step pairs, and a triple with two different middles would give \(3(a-b)=0\) with \(a\ne b\). In the field of order three all three different elements also form a progression. Thus a monochromatic or tricolored input line forces a graph row, while a line using exactly two labels allows no orientation to be a graph row. This reduces both scalar problems to the same coloring test.

## Reproducing the sharp finite bound

**COMPUTED.** At the index \(x+3y+9z\), in increasing order, read the following 27 symbols. A dash is a missing input.
    
    - - - - - - - - 0   0 0 1 0 0 1 1 1 2   1 1 0 1 1 0 0 0 2

The 19 remaining points contain 33 affine lines, each with exactly two colors. All three output labels appear. In particular, the output image itself contains the progression \(0,1,2\).

For the upper bound it suffices to exclude 20 points, since restricting a valid coloring preserves validity. The first certificate quotients the \(\binom{27}{7}=888030\) seven-hole patterns by explicit invertible affine permutations. There are 16 orbits. For each representative, depth-first search assigns colors to the most constrained unassigned point, allowing a fresh color as well as previously used ones. The color names are interchangeable for this geometric condition. With 27 colors available, no representative extends to a coloring. The same program finds 12 feasible orbits with eight holes. Build with a C++17 compiler and run with arguments **7 27** and **8 27**.

The second certificate is standard-library Python and reads no output from the first. Seven holes span a plane or the whole space. In the planar case, normalize an affine triangle of holes and choose the other four inside that plane. In the three-dimensional case normalize a tetrahedron of holes and choose the other three freely. These yield \(15+1771=1786\) normalized masks; explicit coordinate changes between ordered bases give the same 16 types. Start with a different color on every retained point. In a line with three different current colors, at least one of the three pairs must be identified. Branch on those three possible merges, discard a partition if it has a monochromatic line, and accept when every line has exactly two colors. Each branch decreases the number of blocks, and any valid final coloring is represented along some branch. All 16 cases fail. The two certificates use different coordinate conventions and different search spaces.

## The full plane and consequences in larger dimensions

**PROVED ON PAPER.** On the full nine-point plane \(\mathbb F_3^2\), every coloring with exactly two colors on each line is the following one up to affine changes of input and permutations of the color names. Give one point a private color. Of the four lines through it, give the other two points on each of two lines the second color, and do the same on the remaining lines with the third color.

Indeed every color class is a cap of size at most four in this plane, which follows by the elementary 5-subset check in the referee. Each of its 12 lines contains exactly one same-color pair. If the class sizes are \(s_i\), then \(\sum_i s_i=9\) and \(\sum_i\binom{s_i}{2}=12\), forcing sizes \(4,4,1\). On each line through the singleton the two other colors must match. Conversely a line away from the singleton meets three different radial directions, hence contains both repeated colors. An invertible linear map carries any pair of distinct chosen directions to any other, proving the classification.

**PROVED ON PAPER using the finite certificate.** For a partial graph over \(\mathbb F_3^n\), \(n\ge3\), with output \(\mathbb F_5\) or \(\mathbb F_3\), at most \(19/27\) of the inputs can be occupied. Partition into parallel three-dimensional affine spaces. The same conclusion holds for maps to an arbitrary odd-order output group whose *used labels* have the property that every three distinct ones form a progression in some order.

## A dimension-dependent bound even with an unlimited choice of colors

**PROVED ON PAPER.** Let \(A\subseteq\mathbb F_3^n\) admit a coloring in which each contained line uses exactly two colors. Write \(R_n\) for the ordinary maximum cap size and \(\alpha=|A|/3^n\). For \(1\le m\le n\),
\[
 \alpha\left(1-\frac{(R_n-1)(3^m-1)}{2(3^n-1)}\right)\le R_m/3^m .
\]
In particular the maximum possible density tends to zero exponentially, uniformly in the number of available colors.

To prove the inequality, write \(L(A)\) for the number of full lines in \(A\). Every such line contains exactly one pair of the same color. Every color class is a cap, so
\[
 L(A)\le\sum_i \binom{s_i}{2}\le |A|(R_n-1)/2 .
\]
Intersect with a uniformly random affine \(m\)-flat. Its expected number of occupied points is \(\alpha3^m\), and a fixed line lies in it with probability \(3^m(3^m-1)/(3^n(3^n-1))\), by counting ordered distinct point pairs. Deleting one point per line of the intersection leaves a cap. Therefore its point count minus its line count is at most \(R_m\). Taking expectations gives the claim.

For an explicit exponential rate, the Ellenberg–Gijswijt monomial bound at \(s=3/5\) gives \(R_n\le3(3\rho)^n\) with \(\rho=(1+s+s^2)/(3s^{2/3})<1\). Put \(\tau=-\log_3\rho>0\) and take \(m=\lfloor\tau n\rfloor-2\) for all sufficiently large \(n\). The parenthesis above is then at least \(1/2\), so \(\alpha\le O(3^{-\tau^2 n})\), where \(\tau^2>0.006\). A large output alphabet therefore cannot rescue the requirement of exactly two colors per input line at positive density. Output alphabets permitting genuine tricolored lines can behave differently. This result concerns ternary input spaces and leaves the ordinary-integer lower coefficient unchanged. [Ellenberg–Gijswijt, Theorem 4](https://arxiv.org/abs/1605.09223)
