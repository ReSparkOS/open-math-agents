# A negative square in the affine marginal construction

**PROVED ON PAPER.** The original reserves in the [affine test construction](Affine-test-marginal-barrier.md) produce a negative squared cubic on sufficiently large integer hosts whenever d≥6. For d≥5, conditioning on any one occupied site already gives a negative squared quadratic. Both conclusions apply to every nonempty progression-free label set B, including an extremal one. They concern this choice of moments. A reserve adjustment below removes these two witnesses.

Let q=2K−1, p=|B|/(2q), a=1/(3m), Δ=dmp/(2q), W=Δ(3m)ᵈ, so W≤p/2. Write Xᵢ for the formal occupancy at site i. In the original construction, the moment assigned to a nonempty legal set S, |S|≤d, is

    (Pr[S ⊂ H] + W a^|S| − Δ)/2.

Here H is the underlying random affine sample. Illegal moments are zero and repeated variables obey Xᵢ²=Xᵢ. The proof uses only the assigned moments. A global probability distribution on all Xᵢ is unnecessary.

**PROVED ON PAPER.** Put Y=N⁻¹Σ₁≤ᵢ≤ₙ Xᵢ on the host {1,…,N}, and write L for its assigned linear moment functional. For every fixed 1≤s≤d,

    lim L(Yˢ) = (pˢ + W aˢ − Δ)/2.

Indeed, in a uniform ordered s-tuple the probability of any repeated index or any progression is at most [C(s,2)+3C(s,3)]/N. For a triple of positions and a choice of its midpoint, the remaining index is fixed by the other two. On all other tuples the displayed legal moment formula is exact. In H the actual density Y_H has mean p and variance p(1−p)/N, since distinct sites are pairwise independent. Thus its moments tend to pˢ. The same argument with a fixed pivot i gives

    lim L(Xᵢ Yˢ) = (p^(s+1) + W a^(s+1) − Δ)/2

for 0≤s≤d−1, using the same exceptional-tuple bound with s+1 positions. The bound remains valid with one position fixed.

Take P(y)=y(y−p)(y−a), Q(y)=(y−p)(y−a). Substitution of the preceding moments gives

    lim L(P(Y)²)       = −Δ(1−p)²(1−a)²/2 < 0    (d≥6),
    lim L(Xᵢ Q(Y)²)    = −Δ(1−p)²(1−a)²/2 < 0    (d≥5).

Dividing the second line by the positive singleton moment yields the squared-quadratic violation for the conditional moments. A degree-two positive-semidefinite test on the unconditional moments is a different test.

**PROVED ON PAPER.** Both signs already hold for N≥6000/Δ. To see this directly, carry the raw terms E[P(Y_H)²] and E[1_{i∈H}Q(Y_H)²] through the calculation. Each is at most Var(Y_H)≤1/(4N), as all the other factors have absolute value ≤1. On each exceptional tuple the actual moment and the comparison value both lie in [0,1], so the error per exceptional tuple is at most one. For at most six positions, C(6,2)+3C(6,3)=75. The sum of the absolute polynomial coefficients for either test is (1+p)²(1+a)²≤4. Thus each displayed limit differs from the corresponding finite value by at most 301/N. The magnitude of the limit is at least Δ/18, since p≤1/2 and a≤1/3.

## A reserve that removes these witnesses

**PROVED ON PAPER.** Replace the original reserve bₛ=Δ(3m)^(d−s)−Δ by bₛ=tₛ=Δ(3m)^(d−s). In the descending repair the earlier strict supersets contribute at most 2tₛΣₖ≥₁3^(−k), with a strict inequality against tₛ because there are finitely many terms. The required addition is nonnegative and at most tₛ+Δ≤2tₛ. Summing over the local subsets, the added mass is at most W≤p/2, so the same normalization and empty atom work. The singleton and pair moments still meet the degree-one positive-semidefinite bound.

The limiting density moments are now those of the genuine mixture with masses 1/2 at p, W/2 at a and (1−W)/2 at zero. The two displayed negative limits become zero. This verifies the removal of their strictly negative limits; higher-degree positive semidefiniteness, including finite-host positivity for these two tests, still requires a separate argument.

**COMPUTED.** The [exact rational checker](../work/phase11_entropy_affine_psd.py) expands both polynomials, compares the resulting moments to the signed limit, and checks a finite-host threshold.

    python work/phase11_entropy_affine_psd.py
