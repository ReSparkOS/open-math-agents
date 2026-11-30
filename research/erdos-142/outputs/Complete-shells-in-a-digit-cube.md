# Complete squared-norm levels in a digit cube

**PROVED ON PAPER.** Fix an integer \(m\ge1\) and \(d\ge17\). Select any set of squared radii \(\mathcal R\) and form

\[
E=\{x\in\{0,\ldots,m\}^d:\ x_1^2+\cdots+x_d^2\in\mathcal R\}.
\]

If \(E\) contains no three distinct points \(x,y,z\) with \(x+z=2y\), then for every \(\epsilon>0\)

\[
|E|\le C_\epsilon (m+1)^{d-2+\epsilon},
\]

with \(C_\epsilon\) independent of \(d,m,\mathcal R\). The radii can be nonconsecutive, depend on \(d,m\), or come from a separate progression-free integer set. The obstruction already comes from progressions whose two endpoints have **the same** squared radius.

At fixed \(d\) the power \(d-2\) is sharp. Some single radius contains at least \((m+1)^d/(dm^2+1)\) points, and the parallelogram identity excludes every nonconstant progression on that level. The proof below bounds a union of any number of complete levels. An earlier bound for arbitrary ellipsoids charges for the number of selected levels. [Mixed-radix ellipsoid bound](Mixed-radix-ellipsoid-barrier.md)

## A certificate from two selected radii

**PROVED ON PAPER.** Work first in \(D=17\) coordinates. Fix an integer \(1\le t<m\), write \(w=\min(t,m-t)\), and take

\[
R=Dt^2+\beta(2t+1)+2f,\qquad S=R+2k,\qquad
\beta\in\{0,1\},\quad 0\le f\le w^2,\quad 1\le k\le w^2 .
\]

The union of the two complete levels \(R,S\) contains a progression. Express \(f=\sum_{i=1}^4 u_i^2\) and \(k=\sum_{i=1}^4 v_i^2\), with all entries nonnegative. Construct a middle point and a step as follows. [Lagrange's four-square theorem](https://leanprover-community.github.io/mathlib_docs/number_theory/sum_four_squares.html)

| Coordinates | Middle \(y\) | Step \(s\) |
|---|---|---|
| First four pairs | \((t+u_i,t-u_i)\) | \((0,0)\) |
| Next four pairs | \((t,t)\) | \((v_i,-v_i)\) |
| Last coordinate | \(t+\beta\) | \(0\) |

All digits of \(y,y-s,y+s\) belong to the cube. The two squared norms of the endpoints are \(R+\|s\|^2=S\), since \(y\cdot s=0\). The middle has squared norm \(R\), and \(s\ne0\).

For any \(0\le R\le Dm^2\), set \(t=\lfloor\sqrt{R/D}\rfloor-1\). Then

\[
D(t+1)^2\le R<D(t+2)^2.
\]

Whenever \(t\ge1\) and \(w^2\ge2D(t+1)\), choose \(\beta\) to be the parity of \(R-Dt^2\). The difference \(R-Dt^2-\beta(2t+1)\) is nonnegative, even, and less than \(4D(t+1)\). Thus this \(R\) admits the certificate against **every** larger radius of the same parity with \(S-R\le2w^2\).

**LEAN-CHECKED.** Theorems `TwoShellProgression.two_shell_progression` and `TwoShellProgression.every_even_gap` give actual 17-coordinate points, membership of every coordinate in the cube, the midpoint identities, distinct endpoints, and exact values of their three squared norms. The second theorem takes the adjacent-square bounds on the lower radius directly. Lean 4.33.1 reports `propext`, `Classical.choice` and `Quot.sound` for both. [Lean source](TwoShellProgression.lean) · [Kernel transcript](../work/phase31_levels_lean.log)

## Counting near the two ends of the range

**PROVED ON PAPER.** Let \(T_m=\max_{1\le n\le Dm^2}\tau(n)\), with \(\tau\) the divisor function. On a fixed shell in \(D\) dimensions, if each of the first \(D-2\) coordinates runs through an interval of at most \(I\) integers, the level contains at most \(4T_m I^{D-2}\) points. Fix these coordinates and apply Jacobi's two-square formula to the remainder. A zero remainder gives just \((0,0)\), and a negative one gives no completion. [Formal proof of Jacobi's formula](https://isa-afp.org/entries/Sum_Of_Squares_Count.html)

For \(t\le m/2\), first put all \(t<2D+2\) aside. Their squared radii and coordinates are bounded in terms of \(D\) alone. For the rest group \(t\) in dyadic bands \(W\le t<2W\). Here \(w=t\), and \(t^2\ge2D(t+1)\). The squared radii in a band span \(O_D(W^2)\) integers. Each parity of selected radii has consecutive gaps greater than \(2W^2\) by the two-radius certificate. Therefore only \(O_D(1)\) radii can be selected per band. Every coordinate is at most \(\sqrt R=O_D(W)\). The contribution of this band is \(O_D(T_mW^{D-2})\), summing to \(O_D(T_m(m+1)^{D-2})\).

For \(t>m/2\), put \(u=m-t\), so \(w=u\). For every point on this shell and every coordinate,

\[
m(m-x_i)\le m^2-x_i^2\le Dm^2-R\le 2Dmu .
\]

All levels with \(u\le\sqrt{2D(m+1)}\) therefore lie in one corner cube containing \(O_D((m+1)^{D/2})\) points in total. This fits the required bound since \(D/2<D-2\). Group the remaining \(u\)'s in dyadic bands \(W\le u<2W\). Each individual \(u\) satisfies \(u^2\ge2D(t+1)\). The squared radii in one band lie inside an interval of length \(O_D(mW)\), using \(D(t+1)^2\le R<D(t+2)^2\). The gap within either parity is greater than \(2W^2\), so at most \(O_D(1+m/W)\) radii can be selected. The corner estimate puts each coordinate in an interval of \(O_D(W)\) choices. Thus the band contributes \(O_D(T_m mW^{D-3})\). Summing this geometric series gives \(O_D(T_m(m+1)^{D-2})\).

This proves a single bound with an absolute constant, since \(D=17\). The elementary divisor estimate \(T_m\ll_\epsilon(m+1)^\epsilon\) follows from the prime factorization. For any \(b>0\), \(e+1\le p^{be}\) for all sufficiently large primes \(p\) and all exponents \(e\ge1\). Each of the finitely many remaining primes contributes a bounded factor \(\sup_{e\ge0}(e+1)p^{-be}\). Apply this with \(b=\epsilon/2\). Finally, for \(d>17\), fix the remaining \(d-17\) coordinates. The slice selects complete 17-dimensional levels with the fixed contribution subtracted, and inherits progression-freeness. Summing over slices proves the stated dimension-uniform bound.

**PROVED ON PAPER.** The same bound holds if the available squared radii on one fixed block of 17 digit positions can depend arbitrarily on all other digits. For every assignment of the other digits, the corresponding fibre must still be a union of *complete* ordinary shells on that block. The 17-dimensional bound applies separately in each fibre, and summing gives exactly the same estimate.

## Integer consequence and scope

**PROVED ON PAPER.** For ordinary positional encoding in radix \(2m+1\), put \(N=(2m+1)^d\). Every coordinate progression gives an integer progression, and the encoding is injective. For every such progression-free union with \(d\ge17\), as \(N\to\infty\),

\[
\log_2(N/|E|)\ \ge\ (2\sqrt2-o(1))\sqrt{\log_2 N}.
\]

Indeed the loss is at least \(d\log_2((2m+1)/(m+1))+(2-\epsilon)\log_2(m+1)-O_\epsilon(1)\). For \(m\to\infty\) apply arithmetic-geometric mean to the two terms, using \(\log_2 N=d\log_2(2m+1)\), then send \(\epsilon\) to zero. For bounded \(m\) the first term alone grows linearly with \(d\). In the balanced regime \(\log_2(2m+1)=d/2+O(1)\), the single-level pigeonhole lower bound realizes the leading coefficient \(2\sqrt2\).

The assumptions that the cube is filled on every selected level and the height is the unshifted sum of squares matter. Selective point deletions inside an annulus, modular row inequalities for the planar tile, and unrelated real weights or centers are outside the theorem. With rationally independent linear coefficients together with 1, a real quadratic height can have a separate level for every grid point, so permitting arbitrary choices of its levels could encode every subset. The Rankin–O'Bryant concentric-sphere iteration for longer progressions uses higher-degree progression restrictions on the radii. [O'Bryant, introduction](https://arxiv.org/abs/0811.3057)

**COMPUTED.** An independent coordinate-by-coordinate enumeration checks every claimed two-level obstruction in the cubes of maximum digit 2, 3, and 4. A second test decodes 5,256 explicit pairs of levels in larger cubes and verifies every digit inequality, every midpoint and all three squared norms in integers. The counting theorem is a paper proof. [Exact checker](../work/phase31_levels.py) · [Run transcript](../work/phase31_levels.log)
