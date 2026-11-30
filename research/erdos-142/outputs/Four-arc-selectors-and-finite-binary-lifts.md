# Four arcs with a three-fifths progression ratio

**PROVED ON PAPER and COMPUTED.** A complete four-selector of the circle has normalized progression mass \(3/5\). The following symmetric one-parameter family has its unique minimum there. An independent four-way lift construction therefore reduces the normalized mass of any base by a factor arbitrarily close to \(3/5\). The optimum over all four-selectors remains open. [General lifting and mixing proof](Complete-dyadic-selectors-and-progression-mass.md)

## Exact minimization

Use a circle of circumference eight with normalized Haar measure. For \(0\le b\le1\), define \(S_b\) by requiring

\[
 |x|\in [1-b,1]\ \cup\ [1+b,2]
\]

in the representatives \([-4,4)\). Ignore endpoints, or consistently assign them to one arc. Reduction modulo two maps the four intervals onto \([0,1-b],[1-b,1],[1,1+b],[1+b,2]\), once almost everywhere. Thus \(S_b\) is a complete four-selector of density \(1/4\).

Write \(R(U)=\Lambda(U)/|U|^3\) with \(\Lambda(U)=\int 1_U(y-t)1_U(y)1_U(y+t)\,dy\,dt\). Two independent endpoints have two equiprobable modular midpoints. Here both endpoints lie in \([-2,2]\), and the second midpoint lies outside this interval apart from null boundaries. Consequently \(R(S_b)\) equals one half the ordinary, unnormalized area of pairs of endpoints in \(S_b\) whose ordinary midpoint also lies in \(S_b\). The factor is \(1/2\) because Haar area contributes \(1/64\) and \(|S_b|^3=1/64\).

**COMPUTED with rational arithmetic.** On the four successive ranges of \(b\), this area calculation gives

| Range for \(b\) | \(R(S_b)\) |
|---|---|
| \([0,1/3]\) | \(1-3b^2\) |
| \([1/3,1/2]\) | \(15b^2-12b+3\) |
| \([1/2,2/3]\) | \(-9b^2+12b-3\) |
| \([2/3,1]\) | \(9b^2-12b+5\) |

For intervals \([i,j],[k,l]\), the ordinary area where \(x+z<v\) is
\[
\big[(v-i-k)_+^2-(v-j-k)_+^2-(v-i-l)_+^2+(v-j-l)_+^2\big]/2 .
\]
Subtract the values at twice the two endpoints of each possible middle interval and sum over the endpoint intervals. All arguments inside the positive parts are affine in \(b\). Their zeros give exactly the interior breakpoints \(1/3,1/2,2/3\). Exact evaluation at three points per range determines each quadratic. Minimizing the four polynomials gives \(b=2/5\) and \(R=3/5\). After dividing coordinates by eight and translating by \(1/8\), the occupied cells on the grid of side 40 are \(0,1,8,9,12,13,14,35,36,37\). [Area checker](../work/phase20_four_arc_selector.py) · [Transcript](../work/phase20_four_arc_selector.log)

## A neutral first binary lift and a strict second one on a fixed finite grid

**PROVED ON PAPER.** Let \(A\) consist of \(n>0\) whole pixels of an even grid of side \(q\), with \(\mu=n/q\). There is a complete once-over-each-retained-point binary lift \(B\) on the grid of side \(12q\) with \(R(B)=R(A)\). A further binary lift \(C\) on the grid of side \(96q\) satisfies

\[
 R(C)\ \le\ R(A)-\frac{1}{72q\mu^2}.
\]

For representatives \(x,z\in A\), put \(w=(x+z)/2\) and \(K_A(x,z)=1_A(w)-1_A(w+1/2)\), with both arguments reduced modulo one. A branch sign \(\sigma=\pm1\) selects one of \(x/2,(x+1)/2\) per \(x\in A\). Conditional on the two endpoints in the lift, the two possible middle points have base \(w\) or \(w+1/2\) according to the parity of the endpoint branches. Exactly one of those middle points is in the lift whenever its base is occupied. Integration gives

\[
 R(B)-R(A)=\frac{1}{2\mu^3}\int_{A^2}\sigma(x)K_A(x,z)\sigma(z)\,dx\,dz.
\]

For the first lift divide every old pixel into six equal subcells and give them the signs \((+,+,-,+,-,-)\), where plus means the lower lift. Write \(u,v\in[0,1)\) for the coordinates within a pair of old pixels. The kernel is constant on each triangle \(u+v<1\) and \(u+v>1\). Reflection \((u,v)\mapsto(1-u,1-v)\) preserves the product of the two signs and exchanges the triangles. Their integrals are equal and sum to zero because the sign is balanced. Every pixel pair therefore contributes zero.

Now take, over each old pixel, the pair of its lower-lift subcells numbered 0 and 3. Each has length \(\ell=1/(12q)\). The ordinary midpoint traverses the two adjacent subcells numbered 1 and 2. Subcell 1 is occupied, and subcell 2 has only its antipode occupied, so the cross kernel is \(+1\) below \(u+v=1\) and \(-1\) above it. On the two cells use respective quarter patterns \(f=(-,-,+,+)\) and \(g=(-,+,+,-)\). The cross integral in unit coordinates equals \(-1/4\): integrating \(f(u)\operatorname{sign}(1-u-v)\) in \(u\) gives \(-2\min(v,1-v)\), which pairs with \(g\) to give the stated value. Multiply both patterns by one shared fair random sign per pair. On every other occupied cell independently take a random multiple of a balanced quarter pattern.

Each diagonal block contributes zero because its kernel is constant and its pattern is balanced. Every cross term from different random signs has expectation zero. The two orders of each selected pair contribute \(-\ell^2/2\) together. Thus some finite assignment has quadratic integral at most \(-n\ell^2/2\); using the preceding formula at mass \(\mu/2\) gives the claim. The endpoint cells lie on the announced \(96q\) grid after the final binary lift. This construction specifies finite sizes throughout and requires no frequency limit. [Exact local pairings](../work/phase20_four_arc_selector.py)
