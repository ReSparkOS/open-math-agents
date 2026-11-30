# Reproducing the critical-cut integer lower bound

**LEAN-CHECKED.** For every sufficiently large integer $N$, there is a set $S\subseteq\{1,\ldots,N\}$ with

$$
|S|\;\ge\;N\,2^{-2.658027\sqrt{\log_2 N}}.
$$

Whenever $a,b,z\in S$ and $a+z=2b$, one has $a=b=z$. The sharper coefficient is $c=2\sqrt{\log_2(1/\theta)}$, where $\theta=77/288+(5/96)\log(5/3)$ and the logarithm in the area formula is natural. Lean gives $2.658026<c<2.658027$ and proves the bound with $c+\varepsilon$ for every $\varepsilon>0$. The matching upper bound for Erdős 142 remains open. [Headline theorem](CriticalCutHeadline.lean) · [Independent statement in terms of actual finite sets](../work/phase16_audit_claim.lean)

## Rebuild

Use Bash, Python 3, Git, Lean 4.33.1 and a Lake project whose Mathlib dependency is at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The recorded check used Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the Mathlib build cache installed. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

Set `PROOF_DIR` to the research directory containing `outputs/` and `work/`. From the prepared Lake project, run

```bash
bash "$PROOF_DIR/work/phase16_check_critical_cut.sh"
```

The script creates an empty directory, discovers each local import of the headline, and compiles the sources in dependency order. Set `BUILD` to an empty directory to retain the objects and each module's compiler output. Set `JOBS=1` to run the same kernel checks sequentially. [Build script](../work/phase16_check_critical_cut.sh) · [Dependency and axiom checks](../work/phase16_critical_audit.py)

## Recorded result

The clean build compiled **31 project modules** and checked the axiom reports for 81 declarations. The independent audit checked four further statements. Two check the exact and rounded coefficients. Two give actual sets in $\{0,\ldots,N-1\}$ and $\{1,\ldots,N\}$ with the stated cardinality and midpoint condition. Both headline theorems and all four audit statements use exactly `propext`, `Classical.choice` and `Quot.sound`. The log includes a SHA-256 hash of the compiled source bytes for every project module. [Clean verification log](../work/phase16_critical_cut_scope_clean.log)
