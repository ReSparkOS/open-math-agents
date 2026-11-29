# A cubic square detects the signed Fourier construction

**PROVED ON PAPER.** Fix 0<ρ≤1/10000. Extend the [quadratic construction](Constant-density-quadratic-primal.md) to degree six by applying its same rule on every support: assign zero to a support containing a proper progression, and assign ρˢ times the signed Fourier product average to a legal support of size s. An explicit cubic polynomial P on 𝔽ₚ has

    L(P²) = −(3/32)ρ⁵ + O(1/p),

with absolute error ≤1300/p for primes p>13. Only moments through degree five enter P² after Boolean reduction. At ρ=1/10000 even arbitrary replacements of all sixth moments leave this square negative for p≥10²⁵. This identifies an obstruction to the direct extension. It leaves other choices of fifth moments open.

## The polynomial

**PROVED ON PAPER.** For a site x write the following quadratic averages, with each sum over every t∈𝔽ₚ:

    Dₓ = p⁻¹ Σₜ X_{x+t} X_{x+2t},
    Sₓ = p⁻¹ Σₜ X_{x+t} X_{x−t}.

Take

    Q = 2ρ² − D_{−2}/2 − D₂ − S₁/2,         P = X₀ Q.

Boolean reduction gives P²=X₀Q². The three centers −2,2,1 are distinct from the occupied pivot 0. This lets us compute almost all terms in its expectation directly.

Let F(t)=1+2 cos(2πt/p)−cos(4πt/p), and put zᵢ=ρF(αi+β) for independent uniform α,β∈𝔽ₚ. For the moment, compute E[z₀ Q(z)²] without reducing repeated indices or deleting prohibited sets. When α≠0 the t-averages cycle over all phases. Writing θₓ=2π(αx+β)/p gives

    Dₓ(z)/ρ² = 1−cos θₓ,
    Sₓ(z)/ρ² = 1+2 cos(2θₓ)+(1/2)cos(4θₓ).

These identities follow by matching opposite t-frequencies; the nonzero coefficients of F are 1 at frequencies ±1 and −1/2 at ±2. Thus Q(z)=ρ²G, with

    G = (1/2)cos θ_{−2} + cos θ₂ − cos(2θ₁) − (1/4)cos(4θ₁).

**PROVED ON PAPER.** Average F(β)G² first over α and then over β, including α=0 in this auxiliary average. At α-frequency 2, the cosines with coefficients (1/2,1,−1) have β-frequencies (−1,1,2), respectively. The remaining cosine has α-frequency 4 and is orthogonal to the first three for each fixed β. Averaging over β multiplies each cross term by the Fourier coefficient of F at the difference of its two β-frequencies. Consequently twice E[F(β)G²] is the quadratic form on (1/2,1,−1) with matrix

        [  1    −1/2      0   ]
        [ −1/2    1       1   ]
        [  0      1     17/16 ].

The last diagonal includes the orthogonal fourth cosine with squared coefficient 1/16. The quadratic form equals −3/16. To restore the actual value at α=0, note |Q(z)|≤34ρ² and |G|≤34. Since |F|≤4, the error caused by replacing that slice is at most 9248ρ⁵/p.

## Boolean repetitions and deleted progressions

**PROVED ON PAPER.** Each term of X₀Q² involves the pivot and zero, one or two independently indexed pairs. Within a pair the two sites depend nontrivially on its direction. Equality between any two different positions imposes a nontrivial affine equation. A progression equation involving positions in both independently indexed pairs has a variable appearing just once. For a progression involving only one pair and the pivot, an identically vanishing slope coefficient can occur in the symmetric or doubled arrangement, but the constant term is then a nonzero multiple of its nonzero center. Thus no coincidence or progression holds identically. For all terms together the fraction of exceptional directions for any one term is bounded by

    [C(5,2)+3C(5,3)]/p = 40/p.

Outside the exceptional directions the raw product gives exactly the prescribed moment. On the exceptional directions both absolute values are ≤1 because 4ρ≤1. The absolute sum of the coefficients of the averaged terms of Q² is at most (2ρ²+2)²≤16. This bounds the change by 1280/p. Together with the exceptional α=0 estimate it proves the claimed 1300/p bound.

**PROVED ON PAPER.** Suppose a proposed cubic-positive extension keeps the primal moments through degree four. If it changes all legal fifth moments by at most ε while still setting progression-containing moments to zero, it changes L(P²) by at most 4ε. Indeed, only products of two pair averages can have five distinct sites; their coefficient absolute sum is (1/2+1+1/2)²=4. Any such extension must therefore change at least one fifth moment by at least 3ρ⁵/128−325/p, in the three specific families sampled by this polynomial.

**PROVED ON PAPER.** A sparse repair also fails. For p≥30000/ρ⁵, any cubic-positive extension preserving the moments through degree four must change fifth moments on at least

    ρ^(5/2) p² / 20480

different affine orbits of legal five-site sets. Here an orbit is counted whenever at least one of its members changes; the extension itself need not be affine invariant.

To see this, fix one ordered pair of blocks from Q² and one affine orbit with five distinct sites. Assign the five sites of an orbit representative to the pivot and the four ordered block positions. There are at most 5! assignments. Within the first block its two sites are x+at and x+bt with a≠b. Their affine combination [b(x+at)−a(x+bt)]/(b−a) equals its fixed center x≠0. Once the representative pivot maps to zero, requiring this combination to map to x fixes the slope of the affine map uniquely, or is impossible. With the map fixed, both directions are fixed. Thus the orbit occurs at most 120 times among the p² direction choices.

For a legal five-set, Cauchy–Schwarz on its triple and complementary pair bounds the new absolute moment by √(ρ³ρ²)=ρ^(5/2). The raw absolute moment is at most (4ρ)⁵≤ρ^(5/2). One orbit therefore changes the square by at most 4·120·2ρ^(5/2)/p². At the stated prime threshold its original negative magnitude is at least 3ρ⁵/64, proving the bound.

## Changing the two harmonics

**PROVED ON PAPER.** The obstruction persists for every fixed real-even seed F(θ)=1+2a cos θ+2b cos(2θ) with zero signed mean progression count. Indeed that count is 1+2a²b, so a≠0 and b=−1/(2a²). For every fixed ρ>0, the same midpoint truncation of the resulting signed moments fails cubic positivity at sufficiently large primes. This statement addresses the two displayed harmonics and all choices of their real coefficients.

In addition to D and S, use the pair average with positions x+t,x−2t. After dividing by ρ² and subtracting the constant, the three resulting signals are 2ab cos θₓ, 2a² cos(2θₓ)+2b² cos(4θₓ) and 2ab cos(3θₓ), respectively. Fix a common nonzero α-frequency s. Choosing anchors s, −s and s/3 gives pure cosine signals at β-frequencies 1,−1,3 in this common α-frequency, up to known nonzero scalar factors. An anchor s/2 gives a signal at β-frequency 2 with an additional orthogonal frequency-4 cosine, whose relative coefficient is τ=b²/a². All these centers are nonzero. The exceptional-direction proof still gives error tending to zero as p grows, with constants allowed to depend on a,b,ρ.

Write z=a². If z<2/3, the equal-weight sum of the pure signals at frequencies −1,1,3 has twice its F-weighted mean square equal to 3+4b<0. If z≥2/3, combine the sum of the two pure frequencies 1,3 with the symmetric pair signal at frequency 2. The matrix of twice their weighted quadratic form is

    [ 2+2b     2a   ]
    [   2a    1+τ²  ].

Here τ²=1/(16z⁶)≤729/1024<1 and 1+b>0. Its determinant is less than 4(1+b−z)=−2(2z²−2z+1)/z<0. Thus some real linear combination has strictly negative weighted square. In each case multiply the resulting quadratic observable by X₀ to obtain the cubic witness.

**COMPUTED.** The [exact arithmetic verifier](../work/phase12_primal_cubic.py) checks the Fourier coefficients, the quadratic form and the absence of identities giving generic progressions. It certifies a negative sign for a specific prime by the finite error bound.

    python work/phase12_primal_cubic.py
