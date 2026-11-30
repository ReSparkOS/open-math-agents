# A finite family of outer-seam heights gives coefficient 2.639735833346

**LEAN-CHECKED.** For all sufficiently large natural numbers $N$ there is a finite set $A$ of integers in $[1,N]$ for which
$$|A|\ge N\,2^{-2.639735833346\sqrt{\log_2 N}},$$
and whenever $a,m,b\in A$ satisfy $a+b=2m$ one has $a=m=b$. The exponent on $\log N$ remains $1/2$. [Ordinary integer and Mathlib statements](SeamPoleHeadline.lean)

**LEAN-CHECKED.** The score induction applies to every finite ordered list of valid rational poles, with arbitrary base midpoints. On the initial patch the score is simply the vertical coordinate. For a new pole $p$ with activation level $u$, put $d=X-p$, $J=d[Y/d-u]_+^{1000000}$ and $c=(10^{-9})^{1000000}/8$. Combine the old score $V$ and $J$ by taking $\max(cV,J)$. This retains a positive floor and a uniform upper bound of one. The higher pole satisfies the curved guard on all earlier exceptional endpoints. On a newly admitted endpoint the activation margin makes $J$ large enough to pay for twice the old score at the midpoint. The proof classifies rows by endpoint and works on all eligible base midpoints regardless of their tags. [Single score](SeamPoleScore.lean) · [Induction](SeamPoleInduction.lean) · [Physical modular rows](SeamPoleGeometry.lean)

**LEAN-CHECKED.** The original 128-interval construction from 0359 has area at least $0.2989424782$ (the 179 rational trapezoids represent its outer contribution). A different partition gives a stronger floor with thirteen poles and twenty-four outer trapezoids. It isolates the part where the linear guard dominates, chooses each pole at the right endpoint of its interval, and bounds the curved boundary from above by a rational tangent. Together with the retained inner witness this gives area at least $0.29894431539$. The stronger integer coefficient follows from this second area floor. [Original partition](SeamPoleMass128.lean) · [Thirteen-pole partition](SeamPoleMass.lean) · [Coefficient enclosure](SeamPoleCoefficient.lean)

**Verification.** Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned Lake project, run

    bash /path/to/research/erdos-142/work/phase19_check_shifted_cut.sh phase64_pole_family_clean.py

The run compiled 69 project modules from source and checked 176 axiom reports plus a separately stated finite-integer theorem. The 128-pole mass file is a separate build target. The [rational certificate generator](../work/phase64_family_mass.py) emits either area file; pass `--original-128` for the earlier partition. The [clean-build driver](../work/phase64_pole_family_clean.py) checks the stronger integer headline. Independent collaborator review of this new headline is pending at publication.
