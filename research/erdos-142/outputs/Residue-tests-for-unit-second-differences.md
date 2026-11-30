# Exact two-spacing restrictions and the limits of residue tests

**PROVED ON PAPER.** Write \(D_df(j)=f(j-d)+f(j+d)-2f(j)\) for an integer-valued sequence on \(N\) consecutive sites. A *unit* is the integer equality \(D_df(j)=1\). The zero-free assumption means \(D_df(j)\ne0\) at every admissible spacing and center. Three conclusions separate exact tests from their modular approximations.

1. If every radius-\(b\) test is a unit, the largest possible limiting proportion of units at radius \(a\), for fixed \(b\nmid a\), is exactly \(1-2\gcd(a,b)/b\). The upper bound holds for integer-valued sequences without a zero-free hypothesis; the attaining examples are globally zero-free.
2. A single zero-free sequence on \(N=2\cdot 4^k\) sites can have at least \(N/4\) actual units at *every* dyadic spacing \(2^j\le N/8\). Thus a recursion using these spacings needs more information than their unit densities.
3. Six requested units on eight sites have a common rational solution with odd denominator and no zero at any spacing. They pass every sufficiently deep dyadic modulus, coherently, although there is no integer solution. Separately, a positive proportion of all rows can survive any prescribed finite dyadic sieve in globally zero-free sequences with no exact unit at all.

The underlying question counts unit rows over all spacings, with no bound on \(|f(j)|\). [Integer-graph reduction](Unit-second-differences-on-an-integer-graph.md)

## A sharp two-spacing theorem

Suppose \(D_bf=1\) at every admissible center. Take \(N\ge 2b+1\). Along each residue line,

$$f(bt+r)={t\choose2}+u_rt+v_r,\qquad u_r,v_r\in\mathbb Z,\quad 0\le r<b.$$

This follows by integrating the constant second difference, fitting the first two values on each residue. For the forward \(a\)-step \(f(x+a)-f(x)\), its coefficient of \(t\) at \(x=bt+r\) is

$$e_r=\left\lfloor (r+a)/b\right\rfloor+u_{(r+a)\bmod b}-u_r.$$

Consequently the second difference \(D_af(bt+r)\) is affine in \(t\) with slope \(e_r-e_{r-a\bmod b}\). For \(g=\gcd(a,b)\) each orbit under \(r\mapsto r+a\bmod b\) has \(b/g\) residues and the \(e_r\) on it sum to \(a/g\), by telescoping. When \(b\nmid a\) their mean \(a/b\) is nonintegral, so the cyclic list of integers is nonconstant and has at least two changes. At least \(2g\) residues support at most one unit apiece. Allowing all sites of the other residues gives

$$\#\{j:D_af(j)=1\}\le (b-2g)\lceil N/b\rceil+2g.$$

If \(b\mid a\), one instead has \(D_af=(a/b)^2\) everywhere it is defined. By dividing indices into step-\(d\) chains all these statements also apply to spacings \(ad,bd\). There is a stability version: with \(F\) failed radius-\(b\) tests, the radius-\(a\) count is at most \((1-2g/b)N+O((a+b)(F+1))\). Split the ordered center interval into consecutive runs of passing tests. On the sites of any run, all radius-\(b\) tests internal to that run pass. Apply the displayed bound within runs of length at least \(2b+1\), treating the shorter runs, centers within \(a\) sites of a run boundary, failed sites and the two original boundary strips by the stated error.

For sharpness write \(a=g a', b=g b'\); here \(b'>1\). Uniquely express each \(x\) as \(h+g(b't+a'i)\) with \(0\le h<g,\ 0\le i<b'\) and \(t\) integral. Use height

$$f(x)={h\choose2}+{t\choose2}+{i\choose2}+\ell(h,t,i)$$

with a fixed integer linear functional \(\ell\) chosen for this finite interval. Whenever an index progression has a nonzero vector second difference in \((h,t,i)\), choose \(\ell\) to exclude both scalar values 0 and 1; this avoids finitely many proper affine hyperplanes and is possible over the integers. Otherwise the coordinate triple is an ordinary vector progression, and the three binomials give a sum of squares of its coordinate steps, positive for distinct sites. Radius \(b\) changes just \(t\) by one. At radius \(a\), each interior \(i=1,\ldots,b'-2\) allows just a unit change in \(i\); each boundary \(i\) has a nonzero second difference in that coordinate. This attains precisely the stated limiting proportion. The heights can be arbitrarily large.

## Consecutive returns at twice the spacing

Along a step-\(d\) chain, denote its consecutive radius-\(d\) curvatures by \(a_i\) and the radius-\(2d\) curvatures by \(b_i=a_{i-1}+2a_i+a_{i+1}\). Suppose \(a_0=a_m=1\) and all intermediate \(b_1,\ldots,b_{m-1}\) are units, with \(m\ge1\). Solving the recurrence gives

$$4a_i=1+(-1)^i(3+v i),\qquad v\equiv2\pmod4.$$

The congruence follows from \(a_1\in\mathbb Z\); for \(m=1\) the same formula fits its endpoints. If \(m\) is even the final equality forces \(v=0\), contrary to that congruence. If \(m\) is odd it forces \(vm=-6\), hence \(m=1\) or 3. When \(m=3\) the two interior \(a_i\)'s are zero. Thus on a globally zero-free sequence any two radius-\(d\) units connected by a complete run of intermediate radius-\(2d\) units must be adjacent. On a chain with \(F\) failures of its radius-\(2d\) tests there are at most \(2(F+1)\) radius-\(d\) units: split the radius-\(d\) index interval at failures, retaining each splitting point as a shared endpoint.

The exact no-zero hypothesis gives one further restriction. If \(a_i=a_{i+1}=1\), then \(b_{i-2},b_i\) cannot both be one when the tests exist. Otherwise \(a_{i-1}=-2\) and \(D_{3d}\) at index \(i-1\) is \(b_{i-2}+a_{i-1}+b_i=0\). Likewise \(b_{i+1},b_{i+3}\) cannot both be one. Hence a complete run of at least five consecutive \(b\)-units covers at most one \(a\)-unit, including the \(a\)-index just before and just after the run.

## Many actual units at every dyadic spacing

Let \(k\ge2,\ M=4^k,\ N=2M\). On the first half of the interval use the \(k\) base-four digits of \(x\). On the second half express \(x-M\) using radices \(2,4,\ldots,4,2\), with \(k-1\) occurrences of 4. Use disjoint coordinates for the two digit vectors (zero on the other half), and include the half index as one further coordinate. This is an injective finite coordinate vector \(z(x)\). As above take \(f(x)=\sum_j {z_j(x)\choose2}+\ell(z(x))\), choosing \(\ell\) to avoid zero and one when the vector second difference is nonzero. All scalar second differences on proper index progressions are nonzero.

In the first half every spacing \(4^s,\ 0\le s<k\), sees exactly \(M/2\) sites with digit \(s\) equal to 1 or 2. At all these centers the two neighbors stay in the same half and change just this digit by one, giving a true unit. In the second half the same argument gives \(M/2\) centers for every spacing \(2\cdot4^s,\ 0\le s<k-1\). Between them these cover every power of two through \(N/8\). These are only logarithmically many spacings among the \(O(N)\) possible ones.

## What inspection modulo powers of two can miss

**Integrality obstruction.** For \(m=5\) in the recurrence above, without integrality the only possible list is

$$ (a_0,\ldots,a_5)=(1,-1/5,2/5,2/5,-1/5,1). $$

Integrate twice to get eight rational site values. All four radius-two curvatures are one, and both radius-three curvatures are \(12/5\). All tests are nonzero modulo \(2^h\) for every \(h\ge3\), and all six requested units pass. The reductions are compatible across levels, since 5 is invertible modulo every power of two. The simultaneous six equalities have no integer solution. More generally every odd \(m>3\) coprime to 3 gives an example with \(v=-6/m\). All \(a_i\) have odd denominator and are nonzero: a zero would require \(3i=m\) or \(3i=2m\). At even radius \(s\) the curvature is \(s^2/4\). At odd radius it is \((s^2-1)/4+a_i\), centered at the corresponding nearest-radius curvature \(a_i\). These formulas follow by summing \(a_j\) with triangular symmetric weights: their alternating sum is 0 for even \(s\), 1 for odd \(s\), and their alternating first moment is zero. Since \(a_i>-1/2\), all radii \(s\ge2\) have positive curvature. The finite rational sequence therefore has no zeros modulo all sufficiently high powers of two.

**Dense finite-precision false positives.** Fix any \(H\ge2\). Let \(r_i=1\) on the first and last fifths of the interval and zero in the central three fifths, using floors at the cuts. Set \(f(i)=2^H i^2+r_i\). All proper second differences exceed one. Nevertheless \((1/10+o(1))N^2\) different rows have \(D_df(j)\equiv1\bmod 2^H\), simultaneously passing every lower level. For \(r\) a unit requires one outer endpoint and one central endpoint with a central midpoint. After scaling the interval to length one, the admissible pairs with the outer endpoint on the left have area \((1/5)(3/5)-(1/5)^2/2=1/10\); reflect for the other edge. The integer parity condition on the pair of endpoints halves the resulting \(1/5\). Lattice counting on finitely many polygons gives the stated limit. This example permits modular zeros on other rows. The preceding eight-site example also excludes modular zeros at sufficiently high precision.

For comparison the number of odd curvatures is exactly \(\sum_{s=0}^1 u_s v_s\), where \(u_s,v_s\) count even and odd heights on the index parity class \(s\). Indeed an odd curvature requires opposite-parity endpoint values; each pair of endpoints in the same index parity determines a unique midpoint. This gives the sharp parity-only bound \(\sum_s\lfloor n_s^2/4\rfloor=N^2/8+O(1)\) with \(n_s=u_s+v_s\). Arbitrary parity patterns can occur with all curvatures positive by adding a sufficiently large even multiple of \(i^2\). The exact two-scale results depend on integer equalities that the single cut mask discards.

**Parity across all valuations.** For \(N=2^k,\ k\ge2\), let \(p_s\) be the proportion of odd second differences among *all* rows with \(v_2(d)=s\), and let \(\alpha_s\) denote the corresponding proportion of exact units. With \(I\) uniform on the sites set

$$ U_t=E[(E[(-1)^{f(I)}\mid I\bmod 2^t])^2]. $$

The quantities \(U_t\) increase to \(U_k=1\) by conditional variance. Each pair of endpoints at the specified valuation belongs to opposite children modulo \(2^{s+2}\) of a common class modulo \(2^{s+1}\). Every such pair gives one row and all classes have equal sizes. If a class has child means \(h_0,h_1\), their endpoint-product mean is \(h_0h_1=2[(h_0+h_1)/2]^2-(h_0^2+h_1^2)/2\). Therefore

$$p_s=\frac{1-2U_{s+1}+U_{s+2}}2,\qquad
\sum_{s=0}^{k-2}(\alpha_s-1/2)_+
\le\sum_{s=0}^{k-2}(p_s-1/2)_+
\le\frac{1-U_1}{2}\le\frac12.$$

Coloring sites by their highest bit gives \(p_s=1/2\) except \(p_{k-2}=1\). The absolute bound \(1/2\) is sharp even for exact units on globally zero-free functions: use the two-coordinate binomial construction with \(b=N/4\), \(x=bt+r\), whose every radius-\(b\) test is a unit. This is the only spacing of valuation \(k-2\). The inequality controls excess above half and gives no decay for much smaller unit fractions.

**COMPUTED.** The checker evaluates every spacing of its finite witnesses, tests the compatible eight-site residues, verifies the valuation formula on every 16-site parity mask, and independently exhausts short recurrence segments. [Exact checker](../work/phase45_residue.py) · [Transcript](../work/phase45_residue.log)
