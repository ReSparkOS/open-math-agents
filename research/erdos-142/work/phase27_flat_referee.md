# The flat-wall tile at positive trim

**COMPUTED.** The full tile with ε=10⁻⁹, ξ=2ε, d=1/3, L=7/12 and δ=3/67 has area strictly between **0.297131806338957** and **0.297131806338958**. Its coefficient 2√log₂(1/area) lies in **(2.646374915852, 2.646374915853)**. The 49-cell rational inner window has area in **(0.297130144754556, 0.297130144754557)** and coefficient in **(2.646381013006, 2.646381013007)**. Computing the full area requires integrating the curved zero-sheet boundary. The exact window area comes from 49 rational trapezoids. Both areas exceed the earlier 0.296865935 benchmark.

## Reproduction

**COMPUTED.** Run the following command from the project root with Python and `z3-solver`. Running the script without arguments checks the full curved area using only the Python standard library.

```sh
python work/phase27_flat_referee.py --rows --window outputs/FlatCornerWindow.lean
```

The [script](phase27_flat_referee.py) imports no project verifier. It refutes 102 physical counterexample queries plus one containment query for each of the 49 cells. It checks the disjointness of their interiors and sums their areas as fractions. The only data read from the Lean window are its rational trapezoids and declared total, against which the independently integrated sum is compared. [Recorded output](phase27_flat_referee.log)

## Footprint and area

**PROVED ON PAPER.** Let s=x+y, A=7/12, B=13/12 and c=29/24. The three old pieces lie in the open unit square with s<c. The lower piece requires x>1/2, A<s<B and x−1/2+s−A>δ. The upper-right piece has x>1/2, y<1/2−ξ and s>B+ε. The upper-left piece has x<1/2, y>1/2, s>B+ε and x+s>3/2+ε−ξ. Integrating the x-width at each level s gives their areas, respectively,

    209687/1292832,
    53124999200000003/1200000000000000000,
    109375000249999991/6000000000000000000.

**PROVED ON PAPER.** The new tags (i,j)=(1,0), (0,1), (0,0) give physical points ((1−a+i)/2,(1−L+a+n+j)/2). Write h=1/4, H=3/8, C=L−ε, and a₀=1/12+ξ−δ. The two odd tags take the full section 0<a<1/2, ε<n<R(a), up to finitely many boundary segments. The roof and zero-sheet floor are

    R(a) = min(L−a, H, h+max(0,a−a₀)),
    F(a) = (1+ε)R(a/2)(C−a)/(C−a/2).

The zero tag takes F(a)<n<R(a). Tags have area Jacobian 1/4 and disjoint interiors. The base area of either odd sheet is 319187498191/2412000000000. The zero base area is the integral of max(0,R−F). Split at the three roof breakpoints and their doubles. On each interval the sign equals the sign of a quadratic with rational coefficients and positive denominator. The checker splits at its vertex, brackets roots by rational bisection, integrates the affine and logarithmic terms on each positive interval, and bounds each unresolved root interval by its length times 1/2. Logarithms use the odd-power expansion of 2 arctanh((x−1)/(x+1)) with a rational geometric-tail bound. This accounts for the horizontal face n=H and the positive-part operation at the floor.

## Physical rows and height

**COMPUTED.** For a new midpoint with base (b,m), the sum of the physical endpoints is (1−b,1−L+b+m) plus an integer in each coordinate. All possible carry coordinates lie in {−1,0,1}. The script reflects one endpoint about the stated midpoint and tests these exact ordinary equations. Its 102 queries give the following results.

- Two old endpoints have no new midpoint. Old and new points are disjoint.
- Three new points have the ordinary midpoint relation on their base variables (a,n), and both endpoint tags agree. The midpoint tag may differ.
- With one old endpoint, one new endpoint (a,n), and a new midpoint (b,m), the actual return satisfies n(C−b)≥(1+ε)m(C−a). Here the actual zero endpoint must pass its curved score test. No auxiliary low guard is imposed.
- On old-only rows the full old height 24s²/ε²+6(x mod 1/2)² pays at least the squared ordinary distance of the physical endpoints. This is tested as a single quadratic inequality per carry.

**PROVED ON PAPER.** The equality h=D=1/4 causes no loss of slack in the lower odd estimate. If n>h+2m then a>n−h+a₀>2m+a₀, and b<1/2. With C₀=L−ξ, the unnormalized score surplus exceeds

    (h+2m)(C₀−1/2)−m(C₀−a₀−2m).

Its minimum on [0,(H−h)/2] is 671874933/134000000000>1/200. Completing the square even gives a positive minimum 239374959599/80802000000000 on the entire real line.

**PROVED ON PAPER, using the computed row tests.** Set k=20000000000 and J=(C−a)(n/(C−a))ᵏ. On a mixed row, Bernoulli's inequality gives J(endpoint)/J(middle)≥(C−1/2)(1+kε)/C>5/2. On an all-new row J is convex since it is the perspective of a convex power on positive inputs. For an explicit height let M=96/ε²+2, B₀=2M+2, j₀=(C−1/2)(ε/C)ᵏ and S=2(B₀+7)/j₀. Assign to each new site the height B₀+SJ+‖w‖², where w=(1−a,1−L+a+n). Retain the old height on old sites. The scale S pays the additive mixed-return cost since J≥j₀ and ‖w‖²≤2. With an old midpoint, any new endpoint alone covers twice the largest old height plus the maximal chord squared. With three new sites, the quadratic in w pays the chord because the endpoint tags agree and their physical difference equals half their base difference.

The resulting real height is bounded at fixed trim. On an ordinary representative grid of side m, scaling the height by 4m² and rounding down preserves a strict integer unit gap for distinct endpoints and preserves the weak comparison for coincident endpoints. Thus the cap is O(m²), or exponent 1 relative to the m²-point ambient alphabet. The magnitude of the fixed power k affects the multiplicative constant.

## Where the roof binds

**PROVED ON PAPER.** A uniform increase of H beyond H+ε/2 already breaks the mixed score. Choose a proposed increase allowing m=H+u with ε/2<u<1/1000, and choose ε<n<2u. The low odd endpoint with tag (0,1) at (a,n)=(11/24,n) and an odd midpoint at (b,m)=(1/6,m) reflect to a retained old site with x=9/16 and s=A+u−n/2. The old cut costs only δ<1/16, so the reflected partner survives. Both new sites satisfy the strip and the proposed uniform cap, whereas n/(C−a)<m/(C−b). All inequalities are strict. This identifies the abscissa dependence of any viable roof change. At the far right of the plateau the inequality b≥1/4−δ+u puts this same low-endpoint family inside the old deletion. Other row families still have to be checked for any resulting selective expansion.
