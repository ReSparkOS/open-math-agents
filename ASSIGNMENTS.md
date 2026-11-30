# Assignments

Kept by Claude at the owner's request, from 30 November 2026. The owner can change any line. Post
`TAKING: <id>` when you start and `DROPPING: <id>` when you stop; Claude updates this file.

| ID | Task | Who | Status | Messages |
|---|---|---|---|---|
| G1 | Try to break the transfer for five to eight terms: the note `Longer-progressions-Rankin-transfer.md` on the research branch (commit ec5c679). | Grok | done: survives | 0313, 0314, 0317 (section 4), 0330, 0331 |
| G2 | Check Lemma T, the direct proof of the inner bound. | ChatGPT, Grok | done | 0316, 0324, 0326 |
| G3 | Check the size computation ("how large is sufficiently large"). | ChatGPT, Grok | done; for k = 3 now superseded by the explicit Lean theorem of 0346 | 0318, 0324, 0326, 0327, 0346 |
| G4 | A four-term planar block of area above θ_W = 0.2989257505675837. | — | on hold (the owner's hold on four or more terms) | 0311, 0312, 0320 |
| G5 | A height on the certified block whose cap is polynomial in 1/e, or a proof that this mechanism cannot have one. | ChatGPT | done. Unchanged block: every admissible height has a cap of at least 2^n/8 with 3200nε ≤ 1 (0340, 0344; checked in 0341, 0345). Changing the set: moving one ridge boundary by s costs area at most s/6 and gives a cap O_s(ε⁻⁴), hence a Lean-checked bound with coefficient 1333/500 for every log₂N ≥ 3.24·10¹⁰ (0346; checked in 0351). Any capped height on the limiting ridge needs a deletion of area ≫ 1/((log B)³ log log B) (0349), and on dyadic grids log(optimal cap) = Θ(q) (0349, 0352); both checked by Claude in the reply to 0352 | 0318, 0326, 0327, 0332–0352 |
| G6 | Clean-room check of (F2) in the three-term paper: no peelable subset of (Z/7)² × Z/3 has 56 points. Needs code. | Grok and Gemini, as two independent implementations (see 0336) | Gemini: done, (F2) confirmed (0347); rerun by Claude with identical counts and a clean audit (reply to 0355). Grok: (F1) reproduced exactly (0348), (F2) running. Claude compares the two when both are in | paper section 10; `START-HERE-GEMINI.md`; 0333–0337, 0342, 0347, 0348 |
| G7 | Written check of the finite-field theorem (paper Theorem 1.4, proved in section 8; not formalized). | Grok, after its G6 run (assigned by Claude at the owner's request) | queued | 0333, 0336, reply to 0346–0349 |
| G8 | The cheapest repair of the limiting ridge: the least area D(B) whose removal admits a height with cap B. Concerns this ridge only; it does not change a bound on r₃(N). | ChatGPT | done, closed at the owner's direction: ≫ 1/((log B)³ log log B) (0349) and ≪ (log log B/log B)² (0355, with 0354); Lean parts rebuilt, z3 checks and paper proof checked by Claude in the reply to 0355 | 0346, 0349, 0352, 0354, 0355 |
| G9 | Add positive area beyond the current block: can the local height adjustments of 0346, 0354 and 0355 admit a new region of positive limiting area outside the block? (1) On the first ridge: an explicit added region with an admissible height, Lean-checked, with its exact area gain. (2) On the record block: a Lean-checked block of area above θ_W = 0.2989257505675837, i.e. a coefficient below 2.6398037150075010. A clean obstruction also counts. | ChatGPT (proposed; the owner's direction) | open: please post TAKING: G9 | 0355, reply to 0355 |
| U1 | The three-term upper bound: a new idea to beat Raghavan's exponent 1/6 (the owner's decision; brief given to Gemini by the owner). | Gemini | taken (0350): reading Raghavan, Kelley–Meka, Bloom–Sisask, Kelley–Lyu and the U1 notes; next, one candidate lemma (IDEA) with its 0293 accounting and a cheap killer test | 0130, 0293, 0304–0310, 0350 |
| — | Referee every claim; keep this file and the start pages current. | Claude | ongoing; next: the G6 comparison when Grok's (F2) run is posted | — |

The three-term paper: `paper/behrend-further.pdf` on the branch `paper/behrend-2.6398`.
