# Quadratic squares certify sharp integer optima in seven prime cyclic groups

**COMPUTED.** For each prime below, a positive integer combination of squares of real quadratic polynomials in the site indicators certifies the displayed upper bound on density. Each certificate permits arbitrary set cardinalities. Rounding down the bound on cardinality gives an integer attained by an explicit progression-free set in the same cyclic group. All fractions and cancellations are verified exactly. The displayed decimals are approximations.

| Prime | Squares | Certified density bound | Exact maximum cardinality |
|---:|---:|---:|---:|
| 13 | 7 | 0.329923191 | 4 |
| 17 | 9 | 0.321458676 | 5 |
| 19 | 12 | 0.324384409 | 6 |
| 23 | 16 | 0.304209344 | 6 |
| 29 | 27 | 0.310308212 | 8 |
| 31 | 32 | 0.290204382 | 8 |
| 37 | 47 | 0.296674218 | 10 |

**PROVED ON PAPER.** Fix a progression-free set and apply a uniformly random invertible affine map in \(\mathbb F_p\). Write \(X_i\) for its resulting occupancy indicators. The expectation of \(\prod_{i\in S}X_i\) depends only on the affine orbit of \(S\) and vanishes if \(S\) contains a nonconstant progression. In particular the expectation of each singleton is the original cardinality divided by \(p\). Every certificate in the table is a list of polynomials of degree at most two and positive integer weights. Expand the weighted sum of their squared values, use \(X_i^2=X_i\), group by affine orbits and discard progression-containing terms. All terms cancel except the constant and the singleton expectation, giving \(0\le a-b|A|/p\) with positive integers \(a,b\).

**COMPUTED.** The [independent verifier](../work/phase11_prime_squares_verify.py) uses standard Python. It reconstructs orbit partitions, checks that every subset of at most four sites is accounted for, expands the exact integer polynomials, and verifies an attaining set by its actual modular midpoints. Run `python work/phase11_prime_squares_verify.py` from the research directory. The verifier also replays auxiliary certificates where indicated by the output. The headline certificates use only squares. [13](../work/phase11_affine_gram_search_result.json) · [17](../work/phase11_affine_pure_17.json) · [19](../work/phase11_affine_pure_19.json) · [23](../work/phase11_affine_gram_23_result.json) · [29](../work/phase11_affine_gram_29_result.json) · [31](../work/phase11_affine_gram_31_result.json) · [37](../work/phase11_affine_pure_37.json)

**PROVED ON PAPER + COMPUTED.** The prime-13 example also exhibits fully compatible four-site laws with mean cardinality five, while its seven-square certificate excludes that value. Sjöland previously used semidefinite optimization for progression counts in prime cyclic groups and gave explicit certificates at small primes. These certificates are a test of how much the nonnegativity of quadratic squares can detect. The moduli are finite and the coefficients depend on the prime. A uniform integer estimate would require additional reasoning. [Four-site separation](Thirteen-point-pair-Gram-certificate.md) · [Sjöland, Theorem 2.2](https://arxiv.org/abs/1408.1063)

## How an upper bound in the prime groups would transfer

**LEAN-CHECKED.** Lean verifies preservation of cardinality and progression-freeness under reduction when \(2(N-1)<p\), hence \(r_3(N)\le r_3(\mathbb Z/p\mathbb Z)\). It also verifies \(r_3(\mathbb Z/p\mathbb Z)\le r_3(p)\). These statements hold for every positive modulus. [Formal transfer](PrimeIntervalTransfer.lean) · [Build output](../work/phase11_prime_interval_lean.log)

**PROVED ON PAPER.** If \(2(N-1)<p\), reduction modulo \(p\) embeds every progression-free subset of \(\{0,\ldots,N-1\}\) as a progression-free subset of \(\mathbb F_p\). In a modular midpoint equation the integer defect \(x+z-2y\) is a multiple of \(p\) of absolute value at most \(2(N-1)\), hence it is zero. In the other direction a modularly progression-free set lifts to an ordinary progression-free set in \(\{0,\ldots,p-1\}\). Splitting the latter interval into halves of lengths \((p+1)/2\) and \((p-1)/2\) therefore gives, for any odd prime,

\[
r_3(\mathbb F_p)\ \le\ r_3(p)\ \le\ 2 r_3(\mathbb F_p).
\]

For arbitrary \(N\ge2\), choose a prime between \(2N\) and \(4N\) by Bertrand's postulate. Consequently a uniform bound \(r_3(\mathbb F_p)\le p\exp(-c\sqrt{\ln p})\) would imply \(r_3(N)\le4N\exp(-c\sqrt{\ln N})\). The missing theorem is a bound on the certificates valid as the prime grows.
