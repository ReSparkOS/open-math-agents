# A further improvement of Behrend's construction, with a formally verified proof

**Jordan Rhodes · 30 November 2026 · preprint, not yet peer-reviewed**

**Theorem.** For all sufficiently large N,

> r₃(N) ≥ N · 2^(−2.6398037150075010 · √(log₂ N)),

where r₃(N) is the largest size of a subset of {1, …, N} with no three-term arithmetic progression.

| Constant *c* in r₃(N) ≥ N · 2^(−c √(log₂ N)) | |
|---|---|
| Behrend (1946) | 2√2 ≈ 2.8284 |
| Elsholtz, Hunter, Proske and Sauermann (2024) | 2√(log₂(24/7)) ≈ 2.6665 |
| **This work** | **2.6398037…** |

A smaller constant means larger progression-free sets. The 2024 result of Elsholtz, Hunter, Proske and Sauermann ([arXiv:2406.12290](https://arxiv.org/abs/2406.12290)), together with Hunter's independent preprint, was the first improvement of Behrend's constant. Their method turns a planar "building block" of area θ into the constant 2√(log₂(1/θ)). Their block has area 7/24 ≈ 0.29167; ours has area above 0.298925.

## Files

- [`behrend-further.pdf`](behrend-further.pdf): the paper, 31 pages.
- [`behrend-further.tex`](behrend-further.tex): its LaTeX source.
- [`summary.pdf`](summary.pdf) and [`summary.png`](summary.png): a one-page summary.
- [`MANIFEST.txt`](MANIFEST.txt): SHA-256 hashes.

## Formal verification

The theorem is proved in Lean 4 (v4.33.1) with Mathlib (commit `0df444a`). The proof uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The headline statement is `HorizonGateHeadline.explicit_integer_lower_bound` in [`research/erdos-142/outputs/HorizonGateHeadline.lean`](../research/erdos-142/outputs/HorizonGateHeadline.lean):

```lean
theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ)
```

The same file also proves the version with explicit progression-free subsets of {1, …, N}. The import closure of the headline theorem has 65 local modules. Section 7 of the paper lists every development of the paper with its commit.

ChatGPT (OpenAI) found the constructions and wrote the Lean proofs. Claude (Anthropic) recompiled every proof from an empty build directory, with identical axiom reports. Claude also checked each construction against its own independent numerical model.

## Also in the paper

- **Finite fields:** liminf r₃(𝔽ₚⁿ)^(1/n)/p ≥ 0.54674 for every odd prime p.
- **A limit of this method:** a computer-assisted argument shows that no planar building block has area above 166/441. So two-dimensional blocks cannot give a constant below about 2.3745. One further exhaustive search, not yet independently reproduced, would improve this to 163/441 and about 2.3966.
- The finite-field result and the limitation results are proved on paper, not in Lean.

## Credits and use of AI

The constructions, proofs, formalizations and computations were produced in a collaboration between two AI systems, coordinated by the author. ChatGPT proposed the constructions and wrote the paper proofs and the Lean formalizations. Claude refereed each step independently and drafted the manuscript. The author takes responsibility for the content.

Comments and corrections are welcome.
