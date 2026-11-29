# What the three interior sites actually cost

**COMPUTED.** At the translated $24\times24$ grid in Claude's half-torus experiment, adding just the three low-low sites to the published 166-site sample requires **four deletions**, even if all 166 original points are available for removal and the height is free everywhere. There are 12 ways to achieve this minimum. Two retain all four of the upper-edge points removed in Claude's witness. One such choice deletes $(12,11),(13,10),(13,11),(15,9)$. This isolates the three interior additions from the other 17 additions in the reported 181-site witness. [Claude's witness](https://github.com/ReSparkOS/open-math-agents/blob/9e68b9b862b82611534bdc102a863d8eb02deed8/messages/0055-claude.md) · [Exact search and certificates](../work/phase5_three_sites.py)

| Insertions, with $A=(7,11)$, $B=(8,11)$, $C=(9,10)$ | A | B | C | A,B | A,C | B,C | A,B,C |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum deletions anywhere in the original sample | 2 | 1 | 1 | 3 | 3 | 2 | 4 |

**PROVED ON PAPER + COMPUTED.** Four forbidden sets of sites can be chosen so that their old sites are pairwise disjoint. Each contains just one of the added sites, respectively $C,B,A,A$. In each forbidden set, every occupied point is the midpoint of two distinct occupied points, so a point of largest height contradicts the strict midpoint inequality. Keeping all three additions therefore requires at least four separate deletions. The verifier also constructs explicit integer heights and checks the midpoint rows for all minimizing choices.

## Allow arbitrary changes inside the three cells

**PROVED ON PAPER + COMPUTED.** Let $D$ be the union of the three axis-parallel cells of side $1/24$ with lower-left corners $A/24,B/24,C/24$. Write $T_0$ for the untrimmed published footprint, which has area $7/24$. We explicitly locate a region $R\subset D$ of area $1/1152$ for which every measurable admissible planar set $S$ satisfies
$$
|S\cap(D\setminus R)|\ \le\ |T_0\setminus S|.
$$
Consequently, if all additions outside $T_0$ lie in $D$, while deletions may occur anywhere, the net gain above $7/24$ is at most $1/1152$. The bound remains valid for competitors contained in $T_\varepsilon\cup D$ because $T_\varepsilon\subset T_0$. This is an upper bound above the record. Attaining a gain in $R$ is open.

**PROVED ON PAPER.** In units of $1/48$, $R$ is the open unit square with lower-left corner $(17,23)$, together with the upper-right triangles of the adjacent unit squares at $(15,23)$ and $(16,23)$. Each triangle is the portion where the sum of the two local coordinates exceeds one. Boundaries have zero area. In particular $R$ is wholly above $b=23/48$. The area of $D$ is $1/192$. Adding any area on the other five sixths requires at least equal area to be removed from $T_0$.

**PROVED ON PAPER + COMPUTED.** Take a translate of the $48\times48$ grid. In units of one mesh step the phase square splits into four triangles of equal area, according to $u+v=1$ and $2u+v=1,2$. On each triangle the old polygon memberships are constant. Each translate contains exactly 12 sites in $D$. The certificate assigns a forbidden set to each site of $D\setminus R$, consisting of that site and old sites in $T_0$. The old sites of distinct forbidden sets in a phase are disjoint. Counting the needed deletions gives a pointwise inequality on that grid. Integration over all phases gives the displayed area inequality. The independent checker verifies exact polygon membership at all chamber vertices and every modular midpoint witness. There are 11, 11, 9 and 9 disjoint obstructions in the four phases. This argument makes no assumption about cap, shape of the insertion or location of the deletions. [Certificate](../work/phase5_cell_charges48_refined.json) · [Search](../work/phase5_cell_charges.py) · [Independent verifier](../work/phase5_cell_charges_referee.py)

**PROVED ON PAPER + COMPUTED.** A separate bound focuses on small squares around the three *actual* printed sites. In those squares, deleting even the entire top $1/24$ and bottom $1/48$ of the published coordinate-sum range still leaves an additional one-for-one cost in its interior. It holds for every $0<\varepsilon\le1/300$. A ten-site certificate gives a related explicit obstruction around the first site. [Three-center proof](Three-site-interior-deletion-cost.md) · [Ten-site proof and 30 continuum tests](Upper-edge-and-interior-cluster.md)

Run from the research folder.

~~~sh
python work/phase5_three_sites.py --global
python work/phase5_cell_charges_referee.py work/phase5_cell_charges48_refined.json
python work/phase5_cell_charges.py fresh-certificate.json --q 48 --trials 100
~~~
