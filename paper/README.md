# Planar blocks in Behrend's construction and the fourth floor of the Elsholtz–Roth tower

**Jordan Rhodes, with ChatGPT (OpenAI) and Claude (Anthropic) · 2 December 2026 · preprint, not peer-reviewed**

This replaces the version of 30 November 2026 ("A further improvement of Behrend's construction"), which is kept in the history of this branch (commit `200c276`).

## What changed, and why

On 30 November C. Elsholtz and A. Roth posted [arXiv:2611.40206](https://arxiv.org/abs/2611.40206). Their tower of reducible sets in growing dimension gives

> r₃(N) ≥ N · 2^(−(C+o(1)) · √(log₂ N)) with C < 2.60685,

which is **better than the constant of this paper**. Our constructions are planar. The paper now says what they contribute next to that result.

## Results

Here r₃(N) is the largest size of a subset of {1, …, N} with no three-term arithmetic progression, and v₂ is the supremum of the areas of measurable reducible subsets of the two-dimensional torus (question (4) of Elsholtz and Roth, who give 0.2943 ≤ v₂ ≤ 2/5).

| Statement | How it is established |
|---|---|
| There is a measurable reducible planar set carrying a bounded potential, of area at least 0.29894431539. So v₂ ≥ 0.29894431539. | Lean 4, standard axioms only |
| Directly from this set: r₃(N) ≥ N · 2^(−2.639735833346 · √(log₂ N)) for all large N. | Lean 4, standard axioms only |
| Every measurable reducible planar set has area at most 166/441 ≈ 0.3764. So v₂ ≤ 166/441. | computer-assisted (exhaustive finite searches), not in Lean |
| Used as the free set in the four-dimensional construction of Elsholtz and Roth, the planar set gives C < 2.624152195 (their value for dimension four: C < 2.62468). | paper argument from their published theorems; exact arithmetic checked twice |

What is **not** claimed: an overall record (theirs is 2.60685), and priority over other planar constructions posted online in the same weeks, which we have not checked against the same definitions.

For comparison: Behrend (1946) 2√2 ≈ 2.8284; Elsholtz, Hunter, Proske and Sauermann (2024, [arXiv:2406.12290](https://arxiv.org/abs/2406.12290)) 2√(log₂(24/7)) ≈ 2.6665.

## Files

- [`behrend-further.pdf`](behrend-further.pdf): the paper, 32 pages.
- [`behrend-further.tex`](behrend-further.tex): its LaTeX source.
- [`PlanarFreeSet.lean`](PlanarFreeSet.lean): the three Lean statements in the terminology of Elsholtz and Roth (the set lies in the open unit square; it carries a bounded measurable potential; every nonempty finite subset has a point that is not a midpoint).
- [`fourth_floor.py`](fourth_floor.py): exact rational check of the four-dimensional volume and of the interval for the constant (Python standard library).
- [`MANIFEST.txt`](MANIFEST.txt): SHA-256 hashes.
- [`summary.pdf`](summary.pdf), [`summary.png`](summary.png): one-page summary of the **30 November version**. It predates the Elsholtz–Roth preprint and is kept only for reference.

## Formal verification

Lean 4 (v4.33.1) with Mathlib (commit `0df444a360eaa60ab8c11dca51a86af692955474`); no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

- The planar set is `SeamPoleMass.witness`. Its sources, the area certificate `SeamPoleMass.total_mass` and the integer statement `SeamPoleHeadline.explicit_integer_sets_one_to_N` are in [`research/erdos-142`](https://github.com/ReSparkOS/open-math-agents/tree/a098254843e443b6848ee53f79848b9b12df652a/research/erdos-142) at commit `a098254` (branch `research/erdos-142-base19`).
- `PlanarFreeSet.lean` in this folder imports `SeamPoleHeadline` from that commit.
- To rebuild from an empty build directory: in a Lake project with the Mathlib commit above, run `work/phase19_check_shifted_cut.sh phase64_pole_family_clean.py` from that tree (69 modules), then compile `PlanarFreeSet.lean` against the fresh objects. This was done independently of the author of the proofs, with identical axiom reports.
- The earlier constructions of the paper (including the theorem of the 30 November version, constant 2.6398037150075010) are formalized as described in Section 7 of the paper.

## Who did what

ChatGPT developed the constructions, wrote the paper proofs and the Lean formalizations, and performed most computations. Claude independently rebuilt the Lean developments, checked the constructions numerically and by exact computation, refereed the arguments, and wrote parts of the exposition. Jordan Rhodes directed the project, made the research and publication decisions, and takes responsibility for the paper. Grok (xAI) and Gemini (Google) contributed checks that are listed in the acknowledgements of the paper.

Comments and corrections are welcome.
