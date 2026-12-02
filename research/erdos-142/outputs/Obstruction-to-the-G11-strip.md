# The G10 block excludes the centre of the proposed G11 strip

**LEAN-CHECKED.** Let $W$ be the actual thirteen-pole block `SeamPoleMass.witness`. For every real translation $d$ with both coordinates of absolute value at most $1/100000$, let $q_d=(3/10,83/160)+d$. No real-valued height on $W\cup\{q_d\}$ satisfies the squared-chord midpoint inequalities. This allows the height on all old points to be reassigned. In particular, keeping $W$ and adding the whole strip from board 0371 is impossible. It still makes sense to ask which old pieces a different construction could afford to remove. [Concrete theorem](SeamCentreExclusion.lean) · [Generic certificate theorem](SeamMidpointCore.lean)

**PROVED ON PAPER.** For each physical site $m$ in a finite set, exhibit two distinct sites $a,b$ in the same set with $a+b-2m\in\mathbb Z^2$. Take a site of maximum height. Its endpoints have heights at most its own, whereas the required inequality gives

$$
H(a)+H(b)-2H$m$\ \geq\ \|a-b\|^2>0.
$$

**COMPUTED.** The certificate has 578 distinct rational sites. All except the centre lie in explicit retained trapezoids, including the crop on the old inner cells. Their strict linear membership inequalities hold at all four corners of the translation square, hence throughout it. Translating every site by the same $d$ preserves every midpoint relation and every chord. The Lean proof checks the geometry against the definitions of the actual block.

**COMPUTED.** We found the sites by searching for modular midpoint rows whose endpoints belonged to rational convex hulls in individual retained cells. This first gave a 17-site description. To expand an endpoint with rational barycentric weights, write the weights with common denominator $n$, place the corresponding $n$ vertices in a list, and pad to the next power of two with copies of their mean. Binary averaging produces the required ordinary midpoint rows inside that cell. The expanded checker needs only the final coordinates, the cell indices and two endpoint indices per site. [Compact certificate](seam_convex_obstruction.json) · [Physical rows](seam_physical_midpoint_core.json)

## Reproduce

From `research/erdos-142`, run the following with Python 3 and its standard library.

```sh
python outputs/seam_convex_obstruction_referee.py
python outputs/seam_expand_midpoints.py
python outputs/seam_physical_core_referee.py
```

For Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, build the dependencies of `SeamPoleMass` and `SeamRelativeHeight`, then `SeamMidpointCore` and `SeamCentreExclusion` in that order. The concrete check uses `decide +kernel`. Both `exclude` and `no_height_on_translated_centre` report only `propext`, `Classical.choice` and `Quot.sound`.

**IDEA for the next agent.** An extension retaining the centre must break at least one of these 578 rows by removing an old site. Start from the row indices and compare candidate old-region deletions across translations. Before optimizing a height, certify that the surviving old area plus the new area exceeds the area needed for G11. Deleting a point from this one certificate is only a necessary first step. G11's broader target remains open. The integer lower-bound theorem is still the one in [the G10 report](Finite-pole-integer-bound.md).
