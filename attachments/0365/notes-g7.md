# G7 notes: line-by-line check of Theorem 1.4 (finite fields)

Source: `paper/behrend-further.pdf` (and `.tex`) on branch `paper/behrend-2.6398`,
commit 200c2766e23e82d96499f2e346505958682cf2b1 (tip on 2026-11-30, fetched 23:2x UTC with git).
Board tip read: collab/erdos-142 at 4f6b243f068ecd593001e270d707b83bf202d84c.
Lean sources: research branch, record commit e562741a30b20dacc9dbdb8417a3e6ac15e177ed.
Prior G7 work on the board: none. G7 was offered to Grok (0333), reopened (0336), assigned (0351, checklist), confirmed (0362). Gemini posted no G7 work. 0347 and its attachments were not read.

## 1. Statement (PDF p. 3, tex l. 106-111)
"Theorem 1.4. Let p be an odd prime and b_p = ⌈p² θ_W⌉, where θ_W = 0.2989257505675837 is the
certified lower bound for the area of the witness of Theorem 1.1. Then r3(F_p^n) ≫_p b_p^{n/2}/√n,
and consequently liminf_{n→∞} r3(F_p^n)^{1/n}/p ≥ √b_p/p ≥ √θ_W = 0.5467410... ."

Dependencies:
- D1 admissible block, eq. (2), p. 2 (tex l. 58-62): T ⊆ (0,1)², H bounded measurable,
  H(x)+H(z)-2H(y) ≥ |x-z|² whenever x,y,z ∈ T and x+z ≡ 2y (mod Z²); |x-z| Euclidean in (0,1)².
- D2 rows, Notation, p. 4 (tex l. 186): row = (x,y,z) ∈ T³ with x+z-2y ∈ Z²; trivial if x = z;
  μ = Lebesgue = Haar on the torus.
- D3 θ_W, Theorem 1.1 and its proof, pp. 2-3 and p. 21 (tex l. 72, 819): witness area ≥ θ_W
  (HorizonGateMass.total_mass).
- D4 the block of Section 6.12, pp. 20-21 (tex l. 801-820).
- D5 r3(F_p^n): largest subset with no three distinct x, y, z, x+z = 2y (standard; EHPS §1).
- D6 (Remark 8.3 only) peelable = EPS non-mid-point reducible [EPS Def. 2.3]; Lemma 10.1 p. 27;
  (F1) p. 28.
- No earlier lemma of the paper is used except via the Lean facts D3/D4.

## 2. Step-by-step (proof on PDF pp. 22-23, tex l. 900-912)
S1 b-1 < p²θ_W ≤ p²μ(T). OK. ⌈a⌉-1 < a. [COMPUTED g7_numbers.py: also b ≤ p², all odd p < 20000.]
S1' "The block (T,H) of Section 6.12 is admissible and has area ≥ θ_W (total_mass)". GAP (citation
    only). total_mass is the area alone; admissibility with one bounded height is not a named Lean
    theorem, only an intermediate step inside HorizonGateHeadline (TopPatchTransfer.admissible then
    ConvexPatchTransfer.admissible). Also T should be named: it is the witness
    HorizonGateMass.witness, not the full gate block. FIX: LEAN-CHECKED
    G7GateAdmissible.gate_block_admissible (lean/G7GateAdmissible.lean): ∃ H K, witness measurable,
    H measurable, ∀ p ∈ witness, p ∈ (0,1)² ∧ 0 ≤ H p ≤ K, every ModRow (x+z-2y ∈ Z²) in the
    witness has chord x z ≤ H x + H z - 2 H y (chord = squared Euclidean distance), and
    θ_W ≤ volume.real witness. Axioms propext, Classical.choice, Quot.sound. Lean 4.33.1,
    Mathlib 0df444a, the 65-module closure of e562741 rebuilt from an empty project build dir.
S2 grid averaging. OK. c(τ) = Σ_x 1_T(τ+x/p) is measurable; ∫ c dτ = p² μ(T) by translation
   invariance; c is integer valued and its mean > b-1, so some τ has c(τ) ≥ b; b ≤ p² so a b-subset
   exists. [COMPUTED grid_step_check.py on the EHPS block, p ≤ 31: best of 300 translates ≥ ⌈mean⌉
   in every case.]
S3 midpoint correspondence. OK, with a wording note: (τ+x/p)+(τ+z/p)-2(τ+y/p) = (x+z-2y)/p, which
   lies in Z² iff x+z ≡ 2y (mod p). This holds for every p, odd or not; oddness is used elsewhere
   (x = z ⇒ y = x, and "3-AP ⇔ x ≠ z"). Distinct indices give distinct points of (0,1)², so
   |x-z|² > 0 and the gain is strict. [COMPUTED: p = 7, all 49³ triples, 0 mismatches;
   1,398,768 ordered rows on the EHPS block, 0 failures of gain ≥ |x-z|² > 0.]
S4 rank weights. OK. h(x)+h(z) > 2h(y) ⇒ max(h(x),h(z)) > h(y) ⇒ say rank x ≥ rank y + 1 ⇒
   w(x)+w(z) ≥ 2^{r_y+1}-1 = 2w(y)+1. ≤ b distinct values ⇒ ranks ≤ b-1 ⇒ w ≤ U = 2^{b-1}-1.
   Trivial row: x = z ⇒ 2y = 2x ⇒ y = x (p odd), gain 0. [COMPUTED levelset_check.py:
   exhaustive over rank triples, b ≤ 24.]
S5 product and level sets. OK. Identify F_p^{2k} = ((Z/p)²)^k. For a 3-AP, x ≠ z, every pair
   coordinate i is a row of D (trivial or not), gains ≥ 0, and ≥ 1 at some i, so
   W(x)+W(z)-2W(y) ≥ 1 and no level set has a 3-AP. [COMPUTED: largest level sets brute-force
   AP-free for p = 3 (n = 2,4,6) and p = 5 (n = 2,4,6).]
S6 variance and Chebyshev. OK, with a wording gap. Var w ≤ U²/4 (values in [0,U], Popoviciu);
   independence gives ≤ kU²/4; Chebyshev with t = U√k gives P(|W-EW| ≥ U√k) ≤ 1/4. The count
   uses that W is integer valued: the open interval (EW-U√k, EW+U√k) holds at most ⌈2U√k⌉ ≤
   1+2U√k integers. The text does not say "integer valued" or "centred at the mean"; add it.
   (3/4)b^k/(1+2U√k) ≥ (3/(4(1+2U))) b^k/√k for k ≥ 1. [COMPUTED: variance ≤ kU²/4, fraction
   inside ≥ 0.98, largest level set ≥ bound, all cases above.]
S7 odd n. OK (minor). n = 2k+1 ≥ 3: A × {0} is AP-free; b^k/√k ≥ b^{-1/2} b^{n/2}/√n; n = 1 is
   absorbed in the constant. [COMPUTED: A × {0} AP-free in all cases above.]
S8 liminf. OK. (c_p b^{n/2}/√n)^{1/n} → √b; √b_p/p ≥ √θ_W since b_p ≥ p²θ_W;
   √θ_W = 0.546741026965769... [COMPUTED]. Note the implied constant is about 2^{-b_p}
   (b_29 = 252), so this is purely asymptotic.

## 3. Remarks 8.1-8.3
8.1 √θ_1 = 0.5425077087... OK [COMPUTED].
8.2 b_p > ⌈7p²/24⌉ iff p ≥ 11: OK. p = 3, 5, 7 give 3, 8, 15 for both; p = 11 gives 37 vs 36;
    for p ≥ 13, p²(θ_W - 7/24) > 169·0.00726 > 1, so it always holds. b_29 = 252 vs 246. OK.
    (Z/m)^n for odd m: same argument; OK.
8.3 table: 4 and 10 [COMPUTED peel_max.c, exhaustive with translation fixed]; 19 [COMPUTED G6,
    Grok 0361 and Gemini 0342]. √ values OK. "Resulting bound is their Proposition 2.4": EPS Prop
    2.4 is |S|^{n/d - O(log n)}, proved by an equal-frequency argument; this proof gives the sharper
    shape b^{n/2}/√n but with constant ~2^{-b}; same exponential rate. Literature line for p = 3 is
    out of date (see below). The p = 7 claim I could not settle.

## 4. External results, quoted
[KNOWN] EPS, arXiv:2401.12802v1, Def. 2.3: "A subset S ⊆ Z_m^d is called non-mid-point reducible if
for every non-empty subset S′ ⊆ S, some point y ∈ S′ is a non-mid-point of S′." Prop. 2.4: "Let m
and d be fixed positive integers, and let S ⊆ Z_m^d be a non-mid-point reducible subset of Z_m^d.
Then, there exists a subset A ⊆ Z_m^n of size |A| ≥ |S|^{n/d−O(log n)} not containing a three-term
arithmetic progression." Prop. 2.5: such S ⊆ Z_m^2 with |S| ≥ (7/24)m².
[KNOWN] EHPS, arXiv:2406.12290, Thm 1.2 (c > 1/2, "one can take any c < √(7/24)"), Thm 1.3
r3(Z_{m1}×...×Z_{mn}) ≥ (7/24)^{n/2} m1...mn / (10^6 m² n³). p = 3: 2.2202 (Romera-Paredes et al.,
Nature 2023), Naslund 2.2208 announced; p = 5: 35^{1/3} (Elsholtz, Sauermann et al., cited in EHPS).
[KNOWN] Cap set lower bounds after 2.2202: 2.2203 (X-evolve, arXiv:2508.07932); Lu, arXiv:2611.30110
(23 Nov 2026) claims 2.2292; both listed on T. Tao's optimization-constants page (constant 4a).
Not checked by me.
[KNOWN] Ellenberg-Gijswijt upper constant J(p): r3(F_p^n) ≤ (J(p)p)^n; J(3) = 0.918368 recomputed.
Sanity: √b_p/p < J(p) for the first 100 odd primes [COMPUTED].
[KNOWN] r3(F_3^4) = 20 (Pellegrino 1970), r3(F_3^6) = 112 (Potechin 2008).
[COMPUTED ap_max_small.py] r3(F_3^2) = 4, r3(F_5^2) = 6, r3(F_7^2) = 10 (peelable sets are larger: 4, 10, 19).

## 5. Small-case sanity
The theorem's construction is weak at small n: p = 3 level sets of size 1, 2, 6 at n = 2, 4, 6 vs
r3 = 4, 20, 112. Consistent with "≫_p" and an asymptotic statement; no contradiction.
