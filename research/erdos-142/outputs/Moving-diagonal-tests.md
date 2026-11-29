# Two tests of a moving axis on diagonal sections

**PROVED ON PAPER + COMPUTED.** Each of 2,544 prescribed changes to the published planar EHPS set \(T_{1/10000}\) contains a finite obstruction to any admissible height. The proposals keep all unmentioned points fixed. The two tests allow the reflection axis of occupied diagonal sections to move, then attempt to add area on the empty or sparsely occupied sections identified in [Claude's board message 0051](https://github.com/ReSparkOS/open-math-agents/blob/60cd6a67cff6808ec8bfae128b9f22c5251caade/messages/0051-claude.md). The unrestricted moving-axis construction remains open.

**IDEA, advance decision rule.** Use \(c=x+y\bmod1\) to index diagonal sections, with \(x\) as coordinate on each. Choose a rotation depending on \(c\), followed by an insertion on a different physical band. Each parameter choice specifies a single continuum set before any sampling. Reject it at the first translated grid with a strict midpoint obstruction. Require both phases at \(q=24\) and \(q=48\) before considering \(q=72\); keep the physical regions, phases and \(\varepsilon\) fixed throughout.

**PROVED ON PAPER, constant rotations.** In units of \(1/24\), choose a source band \(s<24c<s+2\), \(s\in\{0,2,4,6\}\), and rotate the old \(x\)-sections there by \(r/24\), \(r\in\{-2,-1,1,2\}\). Include one unrotated control. Insert a rectangle in \((c,x)\) on \(b<24c<b+1\), \(b=10\) or \(15\), with \(0<(24x-a)\bmod24<w\), \(a=0,\dots,23\), \(w=1,2,3\). These are the left and right edges of the empty interval \(5/12<c<2/3\). The nominal area gain is exactly \(w/576\), because each source rotation preserves section length. There are 2,448 parameter choices. [Published construction](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER, tapered rotations.** On each of the same four source bands, rotate by \(\rho(c)=(m/24)\max(0,1-|24c-s-1|)\), \(m\in\{-2,-1,1,2\}\). This angle starts and ends at zero, varies continuously, and moves the section by up to \(1/12\). Try six boundary-attached additions. On either sparse band \(b<24c<b+1\), \(b=16,17\), the old interval is \(1/2<x<c\); append its left neighbor \(11/24<x<1/2\) or its right neighbor \(c<x<c+1/24\). On the empty band \(15<24c<16\), try \(1/2<x<13/24\) or \(c-1/24<x<c\). The nominal area gain in every case is \(1/576\). There are 96 parameter choices.

**COMPUTED.** Each surviving geometry was evaluated on the next translated square grid with points \(((i+u)/q,(j+v)/q)\). Each passed case has an explicit finite integer height. A later failure overrides that finite feasibility.

| Family | Tested at \(q=24\), phase \((1/7,2/11)\) | Survived that phase | Survived \(q=24\), phase \((5/7,7/11)\) | Survived \(q=48\), phase \((1/7,2/11)\) |
|---|---:|---:|---:|---:|
| Constant rotation plus insertion | 2,448 | 99 | 66 | 0 |
| Tapered rotation plus insertion | 96 | 47 | 37 | 0 |

**COMPUTED.** All 99 initial constant-rotation survivors filled the right edge of the empty band. Sixteen of the 66 two-phase survivors could insert a full \(1/8\)-long arc at \(q=24\), an apparent \(1/192\) density gain. Every one acquired an obstruction on refinement. The constant-rotation certificate uses 320, 19 and 22 distinct cores at the three stages; the tapered certificate uses 37, 10 and 37. The same core can exclude several physical proposals. There is no surviving candidate with an asymptotic cap exponent.

**PROVED ON PAPER.** The independent referees reconstruct membership directly using rational coordinates and check that every sampled membership is stable under small common translations. A core consists of occupied lattice sites. For each occupied doubling class in a core there are two distinct core sites with that class as their midpoint. Every occupied member of the class receives the same EHPS height, by applying the nonstrict midpoint condition to coincident endpoints in both directions. A class of largest height contradicts its own strict midpoint row. These finite certificates therefore exclude the continuum sets, for arbitrary real heights and arbitrarily small null changes. To handle a null change, take a small translation of the entire grid avoiding finitely many translates of the exceptional set. The same incidences and midpoint relations persist. The tests leave other bands, angles, insertions and changes to the published set unexamined.

**COMPUTED, reproduction.** The two independent referees use the standard library and share their core and height verification routines. The generators use the earlier orbit-peeling code. [Constant-rotation certificate](../work/phase4_rotating_diagonals.json) · [Referee](../work/phase4_rotating_diagonals_referee.py) · [Generator](../work/phase4_rotating_diagonals.py) · [Tapered certificate](../work/phase4_tapered_diagonals.json) · [Referee](../work/phase4_tapered_diagonals_referee.py) · [Generator](../work/phase4_tapered_diagonals.py)

~~~sh
python work/phase4_rotating_diagonals_referee.py work/phase4_rotating_diagonals.json
python work/phase4_tapered_diagonals_referee.py work/phase4_tapered_diagonals.json
~~~
