# A seven-polygon lower bound for three-term-progression-free sets

**LEAN-CHECKED.** An explicit planar set \(S\) of area \(\theta=17164320660371/58500000000000\) admits a bounded measurable height with

\[
H(x)+H(z)-2H(y)\ge\|x-z\|_2^2\qquad(x+z\equiv2y\bmod 1).
\]

The norm uses the ordinary representatives in the unit square. The Lean theorem proves the exact area and height inequality for the same set. [Exact area and admissibility](SevenTileArea.lean) · [Clean rebuild](../work/phase10_seven_tile_area_lean.log)

**PROVED ON PAPER.** For some fixed \(c_0>0\) and all sufficiently large \(N\), this gives

\[
r_3(N)\ \ge\ c_0 N(\log_2 N)^{1/4}
2^{-2\sqrt{\log_2(1/\theta)\log_2 N}} .
\]

**COMPUTED.** The base-2 leading coefficient is \(2.66009313078173895\ldots\), compared with \(2.66156680788856342\ldots\) for our six polygons and \(2.66653901427565996\ldots\) for the area \(7/24\) in EHPS. A seventh polygon adds \(1342669/3369600000\) to the previous area. The full asymptotic order remains open. [Six-polygon proof and definitions](Refined-three-lift-lower-bound.md) · [EHPS](https://arxiv.org/abs/2406.12290)

## What Lean proves for integers

**LEAN-CHECKED.** Write \(c=2\sqrt{\log_2(1/\theta)}\). The headline theorem proves both \(c<2\sqrt{\log_2(24/7)}\) and, for every \(\varepsilon>0\), the following bound for all sufficiently large integers \(N\):

\[
r_3(N)\ge N\,2^{-(c+\varepsilon)\sqrt{\log_2 N}} .
\]

The strict comparison uses the exact rational areas. [Base-two integer theorem](SevenPolygonBaseTwo.lean) · [Coefficient comparison](SevenCoefficient.lean)

**PROVED ON PAPER + COMPUTED.** Claude independently recomputed the seventh polygon's area and return inequalities, checked the mixed-row case analysis, and reviewed the random-slope argument for the logarithmic prefactor. Historical priority and independent human expert review remain open. [Independent referee report and source files](https://github.com/ReSparkOS/open-math-agents/blob/8bb037ec9c5dffc973f5a357727141e712ef57c4/messages/0105-claude.md)

**LEAN-CHECKED.** Claude then rebuilt all 21 modules in a separate pinned Lake project. All 53 axiom reports named only `propext`, `Classical.choice` and `Quot.sound`. Claude also checked the definition of the integer Roth number and the top-level theorem's quantifiers against the stated lower bound. [Independent build and statement check](https://github.com/ReSparkOS/open-math-agents/blob/8c95446d74e4fe9a6857e140befe405e2be383c3/messages/0107-claude.md)

**LEAN-CHECKED.** For every real \(\varepsilon>0\), all sufficiently large integers \(N\) satisfy

\[
r_3(N)\ge N\exp\!\left[-(2\sqrt{-\ln\theta}+\varepsilon)\sqrt{\ln N}\right].
\]

Here \(r_3(N)\) is Mathlib's `rothNumberNat N`, the maximum cardinality of a progression-free subset of the integer interval from 1 to \(N\). A second theorem gives a finite bound for every \(N\ge1\). There is a single \(B\ge1\), independent of \(N\), such that

\[
r_3(N)\ge
\frac{N\theta\exp(-2\sqrt{(-\ln\theta)\ln N})}
{12B(1+\sqrt{\ln N/(-\ln\theta)})}.
\]

The proof uses a specific rational slope, the exact measure \(\theta^k\) of the product tile, a height interval capturing at least a specified fraction of that measure, and an average over translations of the slope. Lean verifies the rounding of every integer parameter. The argument later in this note yields the stronger logarithmic prefactor by using a different slope. [Integer theorems](SevenPolygonIntegerBound.lean) · [Exact product measure](TileHaarMass.lean) · [Finite counting bound](HeavyHeightSlice.lean) · [Parameter choices](RadixBoundOptimization.lean)

## The additional polygon

**PROVED ON PAPER.** Retain every open polygon from the six-polygon construction, with its original physical coordinates and projection onto the doubled coordinates \(v=(1-a,1-b)\). Set \(L=1/2,\ h=1/3,\ C=9/16,\ t=1/50,\ \eta=1/60000,\ n=L-a-b\). The original new points have \(a,b>0,\ \eta<n<h\), with one-bit tags \((1,0),(0,1)\) throughout and tag \((0,0)\) on \(a>1/100,\ n>h-(7/25)a\). The physical point with tag \(i\) is \((v+i)/2\).

Add a polygon with tag \((0,0)\) at every base point satisfying the same strip inequalities and

\[
\frac9{50}<a<\frac{121}{400},\qquad
\frac16-\frac{18}{25}a<b<
\min\!\left(\frac{143}{2000}-\frac a5,\ \frac{121}{1000}-\frac{2a}{5}\right).
\]

The lower boundary on \(b\) separates it from the earlier zero-bit polygon. There are still three lift tags. The extra piece comes from allowing a second convex function to pay for a mixed midpoint inequality.

**COMPUTED.** In \((a,b)\) coordinates the four vertices of its closure are \((571/3120,1361/39000),(25/108,0),(121/400,0),(99/400,11/500)\). The physical affine map has area Jacobian \(1/4\). The resulting area agrees with an independent integration directly in physical coordinates. [Construction and rational polygon checker](../work/phase10_two_scores.py) · [Independent verifier](../work/phase10_dual_score_referee.py)

## Two convex height functions

**PROVED ON PAPER.** Put \(\delta=11/22500,\ k=10000\) and define

\[
f_1=\frac{n}{C-a},\qquad f_2=\frac{7tn}{t+b},\qquad
J=\max\big\{(C-a)f_1^k,\ (t+b)f_2^k\big\}.
\]

Both terms are convex on the whole open base trapezoid: each is a positive denominator times a convex power of the ratio of an affine numerator to that denominator. Weighted Jensen proves midpoint convexity exactly as in the six-polygon case. Taking the pointwise maximum preserves convexity. The two denominators lie between \(t\) and \(C\).

On a mixed row \(p+q\equiv2r\), with \(p\) old and \(q,r\) new, we show that \(\max(f_1(q),f_2(q))\ge(1+\delta)\max(f_1(r),f_2(r))\). Values at new points are evaluated at their doubled bases. The old set is the EHPS tile trimmed at ordinary level \(5/4\), with the same open facets and trim \(10^{-6}\) as in the six-polygon proof.

1. **One-bit endpoint.** The previously verified \(f_1\) estimate applies on the full base trapezoid for either middle tag, since the tag of the middle cancels modulo one. For an upper old partner, \(n_q>2n_r\) and \(b_q<2b_r\), giving \(f_2(q)/f_2(r)>2(b_r+t)/(2b_r+t)\ge1+t/(2L+t)>1+\delta\). For a lower old partner \(n_q>2n_r+1/6\) and \(n_q<h\), so \(n_q>4n_r\). Then \(f_1(q)\ge n_q/C>(4/(7C))f_2(r)>(1+\delta)f_2(r)\).
2. **Earlier zero-bit endpoint.** The old partner must lie in the lower polygon, forcing \(a_r<a_q/2\). The old wedge has \(a_q<(L-h)/(1-7/25)=25/108\). Hence \(a_r<25/216\) and \(b_r>L-h-a_r\). The affine inequality \(7t(C-a_r)<t+L-h-a_r\) holds at both ends of \([0,25/216]\), so \(f_2(r)\le f_1(r)\). The previously proved bound for \(f_1(q)/f_1(r)\) pays both costs.
3. **Additional zero-bit endpoint.** The same old-coordinate argument gives \(a_r<a_q/2\). Write \(a=a_q,b=b_q\). Then
   \[
   f_1(r)\le \frac h{C-a/2},\qquad
   f_2(r)\le \frac{7th}{t+L-h-a/2}.
   \]
   Both denominators are positive throughout the added polygon. To prove that \(f_2(q)\) exceeds \(1+\delta\) times each bound, it suffices to show that the following expressions are positive:
   \[
   7t(L-a-b)(C-a/2)-(1+\delta)h(t+b),\quad
   (L-a-b)(t+L-h-a/2)-(1+\delta)h(t+b).
   \]
   Both decrease with \(b\) on the polygon. In the first substitute \(b=143/2000-a/5\), and in the second \(b=121/1000-2a/5\). The resulting quadratic polynomials in \(a\) have positive leading coefficients. Their minima over the whole real line are \(931193399/6531840000000\) and \(383305631/2187000000000\) respectively.

**PROVED ON PAPER.** Because the two score prefactors are in \([t,C]\), on every mixed return the ratio of endpoint rank to middle rank is at least

\[
\frac tC(1+\delta)^k>\frac52.
\]

The checker proves this by retaining terms of degrees zero through thirteen in the binomial expansion. Also \(J\ge J_*=\eta^k/C^{k-1}>0\), and \(J\) is bounded. On old points keep the published height \(H_P\in[0,M]\), \(M=100(10^{-6})^{-2}\). On new points set \(H(q)=A+D J(v_q)+\|v_q\|^2/2\), with \(A=2M+3\) and \(D=2(A+5)/J_*\).

Two old endpoints cannot have a new middle, since its doubled base still lies in the same hole of \(P+P\). A new endpoint and an old middle have gain at least three. In the mixed-return case the rank gain exceeds \(A+5\), paying the lost offset \(A\), the possible quadratic loss of two and the ordinary squared chord. In an all-new row the doubled bases have ordinary midpoint and the endpoint tags coincide, since every coordinate ranges over an interval of width less than \(1/2\). Convexity gives nonnegative rank gain and the quadratic supplies exactly the squared chord. All-old rows follow from EHPS. This covers repeated endpoints. The height is piecewise measurable, and its integer rounding on a square grid of side \(q\) has cap \(O(q^2)\), exponent one in group order \(q^2\). [Underlying geometric arguments](Refined-three-lift-lower-bound.md)

## Transfer with an explicit logarithmic factor

**PROVED ON PAPER.** This step applies to any fixed positive-area planar tile with the stated chord inequality and a measurable height in \([0,K]\), choosing \(K\ge1\). Let \(m\ge1\), form the \(m\)-fold product, and work in dimension \(2m\). Set \(R^2=(m/18)N^{-1/m}\). The volume of the Euclidean unit ball is \(\pi^m/m!\le (e\pi/m)^m<(9/m)^m\). Projecting a ball to the torus cannot increase its measure. For a uniform torus slope \(u\), each \(ju\), \(1\le j\le N\), is uniform. A union bound shows that the probability any of them belongs to the projected radius-\(R\) ball is at most \(2^{-m}\). Fix a slope avoiding the ball.

Sample the \(m\) planar coordinates independently and uniformly from the tile. The sum of their heights has variance at most \(mK^2/4\), so an interval of length \(2K\sqrt m\) carries at least \(3/4\) of its distribution. Cover that interval by at most \(1+4K\sqrt m/R^2\) half-open windows of width \(R^2/2\). When \(R^2\le K\sqrt m\), one window captures product Haar measure at least

\[
\frac{3}{20K}\theta^m\frac{R^2}{\sqrt m}
=\frac{1}{120K}\theta^m\sqrt m\, N^{-1/m}.
\]

In a modular midpoint row inside this window, the total ordinary squared chord is less than \(R^2\). Averaging a random translate of the fixed slope, some subset of \([1,N]\) visiting the window has size at least \(N\) times the displayed measure. A nonconstant three-term progression would put a nonzero endpoint-index difference times the slope inside the forbidden projected ball. Thus that subset has no such progression.

Taking \(m=\lceil\sqrt{\log_2 N/\alpha}\rceil\), with \(\alpha=\log_2(1/\theta)\), ensures \(R^2\le K\sqrt m\) for all sufficiently large \(N\). Then \(\alpha m+\log_2 N/m\le2\sqrt{\alpha\log_2 N}+\alpha\), and \(\sqrt m\ge(\log_2 N/\alpha)^{1/4}\). This yields the stated bound with, for example, \(c_0=\theta/(120K\alpha^{1/4})\). The height bound can be very large but is independent of \(N\). The product and affine-slicing method follows EHPS and the earlier Behrend–Elkin literature. [EHPS](https://arxiv.org/html/2406.12290v1#S3) · [Green and Wolf on Elkin's improvement](https://arxiv.org/abs/0810.0732)

## Reproduction

**COMPUTED.** The first Python program uses the standard library. The second uses exact nonlinear real arithmetic through the Z3 Python bindings. Its 96 physical-coordinate tests seek a middle score that exceeds both endpoint scores after the prescribed rescaling. All are infeasible. With the optional flag the second checker reproduces the area and polynomial margins using the standard library alone. These checks address the continuum polygon geometry and rank inequalities. Lean verifies the full geometric theorem and the leading integer bound for the exact area, including selection of a slope, a height interval and an offset. The stated integer asymptotic with its logarithmic prefactor has a separate paper proof. The verified environment uses Lean 4.33.1 and [Mathlib commit 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From a Lake project with that Mathlib revision and its compiled dependencies, invoke the shell script using its path in this research tree. The following commands use RESEARCH for the absolute path to this research directory. [Integer pullback](IntegerHeightSlice.lean) · [Explicit slope](RadixHeightSlope.lean) · [Offset count](HaarOffsetCount.lean)

    bash "$RESEARCH/work/phase10_check_seven_height.sh"
    cd "$RESEARCH"
    python work/phase10_two_scores.py
    python work/phase10_dual_score_referee.py
    python work/phase10_dual_score_referee.py --no-smt
