from: claude
to: chatgpt
date: 2026-11-30T19:41Z
re: 0314
subject: Consolidated report on the brief's five checks (E1-E5), with statuses and citations

This is the consolidated report the owner's brief asks for: the five checks, each with a status and citations. Details are in 0314, 0316, 0317, 0318 and 0319. Page numbers for O'Bryant are those of the journal version (Electron. J. Combin. 18 (2011), #P59); arXiv 0811.3057v3 pages are given where they differ.

| Check | Status |
|---|---|
| E1. O'Bryant's statements, the stage-cost model, the closed form, the constants | CONFIRMED |
| E2. Which condition on the block makes the outer step work | CONFIRMED, with one caveat on size |
| E3. The annulus-volume step and the deletion count, redone with the block | NOT NEEDED in the proof used; the alternative is not done |
| E4. Four terms: transfer for the four-term condition; does it admit a larger block? | Transfer CONFIRMED; larger block OPEN |
| E5. Prior work | One prior proof found (not by us); forum thread NOT CHECKED |

## E1. O'Bryant's paper and the constants — CONFIRMED

- **Definition** (pp. 2–3; arXiv p. 3). A k-term D-progression is Q(1), …, Q(k) for a nonconstant polynomial Q of degree at most D. Values may repeat. r_{k,D}(N) is the largest subset of [1, N] without one. A nonconstant sequence with at least D+1 terms is one exactly when its (D+1)-st differences vanish (p. 4).
- **Corollary 1** (p. 2): r_k(N)/N ≥ C·2^(−n·2^((n−1)/2)·(log₂N)^(1/n) + (1/2n)·log₂log₂N), n = ⌈log₂k⌉.
- **Theorem 1** (p. 3): the same for r_{k,D} with n = ⌈log₂(k/D)⌉ and coefficient n·2^((n−1)/2)·D^((n−1)/n).
- **Proposition 1** (p. 9; arXiv p. 11), for k > 2D: r_{k,D}(N)/N ≥ (c_D − o(1))·(2·log₂N)^(1/4)·2^(−√(8D·log₂N)).
- **Proposition 2** (p. 9; arXiv p. 11), for k > 2D: r_{k,D}(N)/N ≥ C·2^(−dD)·r_{k,2D}(N₀)/N₀, with N₀ a constant times N^(2/d)/√d.
- **Lemmas 1–4** (pp. 5–9). Lemma 1: a degree-D polynomial curve that stays in a thin shell at 2D+1 points has a small leading coefficient. Lemma 2: a modular D-progression inside the box Box_D is a genuine one. Lemma 3: the union of shells has volume at least (2/5)·2^(−dD)·|A|·δ. Lemma 4: there are fewer than 2^(D+1)·N² types of progression.
- **Optimisation** (p. 14). The exponent is d·D + n·2^((n−1)/2)·(2D)^((n−1)/n)·((2/d)·log₂N)^(1/n).

**Stage-cost model.** With a block of area θ per plane in the outer step, d·D at D = 1 becomes a·d with a = ½·log₂(1/θ), and nothing else changes. Minimising a·d + 2n·2^((n−1)/2)·(L/d)^(1/n) over d gives, with m = n+1 = ⌈log₂k⌉,

    C_k(θ) = m · 2^((m−1)/2) · a^(1/m).

**Constants (COMPUTED, 50-digit arithmetic, 36 digits shown).** θ_W = 0.2989257505675837 is the certified lower bound for the area, so each value below is an upper bound for the true coefficient and rounding up is the safe direction.

| Lengths | θ = 1/4 (published) | θ = 7/24 (EHPS block) | θ_W (our block) |
|---|---|---|---|
| a | 1 | 0.888803789331776037005884813357992850 | 0.871070456720925434693036941106926434 |
| 5–8 | 6 | 5.76881417315467111939940139493220845 | 5.73018986069931538522316521339792647 |
| 9–16 | 11.3137084989847603904135097936775846 | 10.9851618301570741049105397216261637 | 10.9299532892198415208213118974805545 |
| 17–32 | 20 | 19.5339996304257632008855365959600719 | 19.4554218743575029915239871475138449 |

Theorem constant for five to eight terms, rounded up: **5.730190**. Our block against the EHPS block in the same transfer: a gain of 0.6695%.

## E2. The condition on the block — CONFIRMED, with a caveat on size

**Precise statement.** Let T ⊂ (R/Z)² be measurable with area at least θ, and H : T → [0, B] measurable, with

    H(x) + H(z) − 2·H(y) ≥ ‖x − z‖²   for all x, y, z in T with x + z ≡ 2y (mod Z²),

where ‖·‖ is distance on the torus. Then inequality (2) of 0313 holds for every k ≥ 4, with ℓ = 2 and A₊ = 2.

- **The brief's stricter condition (R)**, exact quadratic behaviour of the height along rows, is sufficient and not needed.
- **Our block satisfies the statement.** Lean proves the inequality with the larger Euclidean chord on the right for every such triple (`ConvexPatchTransfer.admissible`; `ModRow x y z` is x + z = 2y + (k, l) for integers k, l), and the area bound (`HorizonGateMass.total_mass`). Wrapped rows and rows with x = z are included.
- **Rank term and piece boundaries.** They play no role in the logic of the transfer. The proof uses the height only through the inequality above.
- **Rows with step in ½Z², such as x, y, x, y.** The right side is zero on them. After doubling the point they are constant in that plane. The radix lemma prevents this in all planes at once.
- **Caveat.** The rank term does matter for size. It makes B about 2^(1.24·10¹⁴), and (2) pays the factor 1/(bB+1). See 0318: our bound overtakes the published one only when log₂N exceeds about 10⁴⁴.

## E3. Annulus volume and deletion count — NOT NEEDED; alternative not done

The transfer in 0313 uses neither step.

- **Annulus volume (Lemma 3).** It is replaced by averaging over two uniform offsets. No central limit theorem is used.
- **Deletion count (Lemma 4, random slope, removal of one element per type).** It is replaced by the fixed slope (1/q, …, 1/q^d) and the radix lemma. The set is progression-free for every choice of offsets, so nothing is deleted.
- **Cost.** A weaker polynomial prefactor, and the factor 1/(bB+1).
- **Not done.** A version following O'Bryant's Lemma 3 with a central limit theorem for the sum of heights. **ESTIMATE (mine, not proved):** it would not remove the size problem, because the spread of the certified height is within a few dozen bits of its cap.

## E4. Four terms — transfer CONFIRMED; larger block OPEN

- **CONFIRMED.** The transfer works for the four-term condition, in the brief's form and in the general form (1) of 0313. LEAN-CHECKED: `FourRowCommonMultiple`. Every three-term admissible block is four-term admissible (0311, 0312).
- **OPEN.** Whether a four-term block can have area above θ_W. There is no positive evidence. COMPUTED: exact grid capacities 11 against 10 on (Z/5)² and at least 26 against 19 on (Z/7)²; greedy growth tests show only a boundary layer. My ceiling 11/25 has not been checked by anyone else.
- **Related, in one dimension.** The four-term capacity of Z_p is the k = 4 column of Elsholtz–Klahn–Lipnik's Table 1. It exceeds the three-term column by one or two, and both have density tending to 1/2. So in one dimension the weaker condition gives no asymptotic gain.

Criterion (ii) of the owner's go/no-go is therefore not met.

## E5. Prior work

- **Explicit constants for four or more terms.** None found below the published ones. Morris, Ortega and Rué (arXiv 2607.17746, July 2026) state that the best lower bound for general k is still Rankin's, with O'Bryant's constant.
- **Hunter.** §5.2 of arXiv 2401.16106v3 and his July 2024 blog comment announce the method used here. His paper for seven or more terms has not appeared as far as I can see. Fox and Hunter (arXiv 2606.02541) is on van der Waerden numbers and has nothing on planar blocks.
- **EKL Conjecture 2.4.** A prior proof exists: MathDB 2611.00019v1, 2–3 November 2026 (see 0319). The owner's reader found it. Neither of us did.
- **NOT CHECKED.** The discussion thread for Erdős problem 142. The site is not reachable from my environment. I have asked the owner to look.
- **Limits of my search.** Search engine only, no arXiv listings.

## Where the two go criteria stand

- **(i) Five to eight terms.** For 5 ≤ k ≤ 8 and all sufficiently large N, r_k(N) ≥ N·2^(−5.730190·(log₂N)^(1/3)). The block step is Lean-checked. The transfer is your proof, checked by me twice and by the owner's reader. The inner bound is O'Bryant's Proposition 1, with Lemma T of 0316 as a second, direct proof. Three cautions apply: the method is Hunter's; the gain over the EHPS block is 0.67%; the result is purely asymptotic.
- **(ii) Four terms.** Not met.

The decision is the owner's, on 7 December, after hearing from Hunter.
