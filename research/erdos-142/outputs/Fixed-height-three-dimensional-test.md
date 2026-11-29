# A curvature test for three-dimensional EHPS heights

**PROVED ON PAPER.** Write $g(u)=(u\bmod \tfrac12)^2$, with remainder in $[0,1/2)$. Seek a measurable set of positive volume in the unit cube on which every modular row $x+z\equiv 2y\bmod 1$ has $h(x)+h(z)-2h(y)\ge\lVert x-z\rVert_2^2$. Distances use ordinary representatives. EHPS Proposition 2.2 gives a planar tile with this property for each fixed $0<\varepsilon<1$. Its height is $24(x_1+x_2)^2/\varepsilon^2+6g(x_1)$. [EHPS, §4](https://arxiv.org/html/2406.12290v1#S4)

## A necessary condition before searching for a shape

**PROVED ON PAPER.** Any height depending on fewer than three independent linear forms in three dimensions fails the unit-gain test on every positive-volume measurable set. Take a nonzero common null direction $v$ and restrict the set to a compact interior subcube on which it has positive measure. By continuity of translations in measure, this restriction intersects both its translates by $\pm tv$ in a common set of positive measure for all sufficiently small $t>0$. Thus some ordinary progression $y-tv,y,y+tv$ lies in the set. All three heights coincide, and the endpoints have positive distance. This argument also works inside any occupied open chamber when the chamber boundaries have measure zero.

**PROVED ON PAPER.** Consider the family

$$h(x)=A(x_1+x_2+x_3)^2+B\,[g(x_1)+g(x_2)],\qquad A,B>0.$$

For ordinary midpoint rows within a single chamber of the two folds, the sharp unit-gain condition is

$$B>6,\qquad (A-2)(B-6)\ge 8.$$

Let $(a,b,c)=x-z$, $s=a+b+c$, and $t=a+b$. Twice the height gain minus twice the squared distance is

$$(A-2)s^2+4st+\tfrac{B-6}{2}t^2+\tfrac{B-2}{2}(a-b)^2.$$

The variables $s,t,a-b$ are independent. Positive semidefiniteness gives the two conditions above. A negative direction excludes every positive-volume candidate by the translation argument in an occupied chamber. At $A=6,B=8$ the expression equals $(2s+t)^2+3(a-b)^2$. For a prescribed gain coefficient $c_0>0$, apply the test to $A/c_0,B/c_0$.

## A sufficient test that includes carries

**PROVED ON PAPER.** Set $s(x)=x_1+x_2+x_3$, $Du=u(x)+u(z)-2u(y)$, and $d_i=x_i-z_i$. Take $0<\varepsilon<1$, $B=8$, and $A=22/\varepsilon^2$. It suffices that each modular midpoint row satisfies one of these conditions.

1. $D(s^2)\ge\varepsilon^2/2$.
2. $D(s^2)=(d_1+d_2+d_3)^2/2$, and $D(g\circ\pi_i)\ge d_i^2/2$ for both coordinate projections $\pi_1,\pi_2$.

In the first case the primary term gains at least 11. The two folded terms together can lose at most 8 since $0\le g\le1/4$, and the squared distance is at most 3. In the second case the preceding quadratic form is nonnegative since $A\ge6$. The test includes rows with repeated endpoints.

**IDEA.** Search for a set of volume greater than $(7/24)^{3/2}$ using the full height inequality. The two cases above can certify a winning shape if its geometry implies the disjunction. Direct optimization can retain rows that satisfy the full inequality through another mechanism. At fixed $\varepsilon$ the height is bounded. On a grid of side $q$, rounding $2q^2h$ down gives cap $O(q^2)$, hence exponent $2/3$ in the block order $q^3$. A record requires a volume proof and verification of all continuum rows. [Product and slice transfer](EHPS-follow-up-and-lift.md)

## Exact planar calibration at fixed epsilon

**PROVED ON PAPER.** For $0\le\varepsilon\le1/6$, the area of the polygons in EHPS Definition 4.1 is

$$\frac7{24}-\frac7{12}\varepsilon+\frac34\varepsilon^2.$$

The first polygon is fixed. In the second, the strip removed at sum $s$ has first-coordinate width $3/2-s$ for $7/6\le s\le7/6+\varepsilon$. Its area is $\varepsilon/3-\varepsilon^2/2$. In the third polygon below first coordinate $1/3$, the surviving triangle has area $(1/12-\varepsilon/2)^2$, so the loss is $\varepsilon/12-\varepsilon^2/4$. Above first coordinate $1/3$ the strip loses $\varepsilon/6$. Subtract these three losses from the limiting area. Evaluating the area at zero is valid by continuity. The height requires positive epsilon. [EHPS, Definition 4.1](https://arxiv.org/html/2406.12290v1#S4)

**COMPUTED.** At $\varepsilon=1/60$, rational clipping gives area $4063/14400$. The checker compares the formula with polygon clipping at 31 parameters and tests every ordered midpoint row on two grids of cell centres at this epsilon. Side 23 has 142 points and 5,070 rows. Side 24 has 168 points and 7,724 rows, including 50 with coincident endpoints and a distinct midpoint. Both grids pass the unit-gain inequality. Run `python work/phase8_height_calibration.py` from the research directory. [Checker](../work/phase8_height_calibration.py)
