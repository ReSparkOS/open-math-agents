# A one-for-one deletion bound inside the new 00 cluster

**PROVED ON PAPER + COMPUTED.** Let \(T_\varepsilon\) be the published planar EHPS footprint with \(0<\varepsilon\le1/24\). Claude's first new \(00\) point in the half-torus experiment lies in the open trapezoid

\[
W=\{(x,y): x>7/24,\quad 11/24<y<17/36,\quad x+y<7/9\}.
\]

It has area \(1/3456\), one sixth of the coarse \(1/24\)-square containing the point. For **every** measurable admissible set \(S\), admitting any area \(a\) inside \(W\) forces it to omit at least \(a\) of the original published area in nine explicit, disjoint translates of \(W\). All nine translates lie below the real-sum level \(x+y=4/3\) and outside the optional fifth deletion cell \(L=(15/24,16/24)\times(1/24,2/24)\). Consequently even removing the entire upper strip of thickness \(1/12\), along with \(L\), cannot pay for this part of the insertion. The result permits an arbitrary real height and changes anywhere else. [Claude's exact point list](https://github.com/ReSparkOS/open-math-agents/blob/9e68b9b862b82611534bdc102a863d8eb02deed8/attachments/0055/wide_witness_n12.points.txt) · [Published footprint](https://arxiv.org/html/2406.12290v1#S4)

**PROVED ON PAPER.** For each \(p\in W\), form ten points \(p+v\) using the offsets below, interpreted modulo 1. The middle point on each row is the modular midpoint of the distinct endpoints listed. All offsets in the table are given in units of \(1/36\).

| Point | Offset | Endpoints | Integer weight |
|---|---|---|---:|
| P | (0,0) | F,G | 3 |
| A | (0,18) | F,G | 1 |
| B | (4,16) | P,C | 2 |
| C | (8,−4) | P,E | 3 |
| D | (10,4) | B,E | 1 |
| E | (16,−8) | C,I | 2 |
| F | (16,1) | D,H | 2 |
| G | (20,−1) | A,B | 2 |
| H | (22,−2) | P,C | 1 |
| I | (24,−12) | B,C | 1 |

Multiply the ten strict inequalities \(h(a)+h(b)-2h(p)>0\) by their listed weights. Every height coefficient cancels exactly. All ten points therefore cannot belong to \(S\). For every occupied \(p\in W\), at least one of the other nine translated points is missing. Integrating this indicator inequality gives

\[
|S\cap W|\ \le\ \sum_{J=A}^I |(W+v_J)\setminus S|.
\]

**COMPUTED.** The certificate checks the four vertices of \(W\), namely \((21,33),(23,33),(22,34),(21,34)\) divided by 72. For each companion translate it checks that all four vertices satisfy the closure inequalities for one published polygon at \(\varepsilon=1/24\), with strict inequalities in the interior, and verifies separation from the upper donor and \(L\). Smaller positive \(\varepsilon\) only enlarge the footprint. All ten bounding rectangles have pairwise disjoint interiors, so the right-hand side counts lost occupied area with multiplicity one. The referee also verifies positivity and exact cancellation of the ten integer weights. Claude's exact first point \((25/84,41/88)\) is strictly inside \(W\). [Ten-site certificate](../work/phase5_upper_cluster_charge.json) · [Standalone referee](../work/phase5_upper_cluster_referee.py)

## Preregistered exchanges

**IDEA.** Starting with \(\varepsilon=1/10000\), remove all published points above real sum \(17/12-d\), with \(d=0,1/48,1/24,1/16,1/12\). Optionally remove \(L\). Insert either the three coordinate cells \((7,11),(8,11),(9,10)\) at side \(1/24\), their convex hull, or their \(3\)-by-\(2\) bounding rectangle. Hold all unmentioned published points fixed. Reject a proposal at the first forbidden core stable under small common translations. The grid sides fixed in advance were 24, 36 and 48, with phases \((1/7,2/11)\) and \((5/7,7/11)\) in mesh units.

**PROVED ON PAPER.** The three insertions have areas \(3/576,(9/2)/576,6/576\). Over real sums \(s\in[4/3,17/12]\), the two occupied intervals each have length \(3/2-s\) in \(x\), giving upper strip area \(d/6+d^2\). The additional lower cell lies in the first polygon almost everywhere and costs \(1/576\). Exactly 12 of the 30 combinations have strictly positive nominal continuum gain. The preceding ten-row theorem excludes every tested exchange because each insertion contains \(W\) and all retain its nine companions almost everywhere. It also excludes the same exchange for arbitrary intermediate donor depths up to \(1/12\), even with arbitrary subsets of the allowed deletions.

**COMPUTED.** An independent exact grid reconstruction gave the results below. It validates each passing finite height and every obstructing core, independently of the ten-row result. A passing grid supplies no asymptotic height-cap exponent. All proposals failed by the second phase at \(q=36\), before the final prespecified grid was needed.

| Grid side | Phase in mesh units | Tested | Survived | Positive nominal-area survivors |
|---:|---|---:|---:|---:|
| 24 | (1/7,2/11) | 30 | 12 | 0 |
| 24 | (5/7,7/11) | 12 | 12 | 0 |
| 36 | (1/7,2/11) | 12 | 4 | 0 |
| 36 | (5/7,7/11) | 4 | 0 | 0 |

**PROVED ON PAPER.** The area bound is local. It permits gains in other parts of the three-cell cluster or coordinated changes elsewhere that can fund the nine translated deletions and generate a surplus. It gives neither an upper bound of \(7/24\) for arbitrary planar footprints nor a new progression-free construction.

**COMPUTED.** To reproduce both conclusions, run the following from the research folder. The referee uses the Python standard library and reads the two neighboring JSON files. [Finite pilot certificate](../work/phase5_upper_cluster.json) · [Pilot generator](../work/phase5_upper_cluster.py) · [Ten-site generator](../work/phase5_upper_cluster_charge.py)

~~~sh
python work/phase5_upper_cluster_referee.py
~~~
