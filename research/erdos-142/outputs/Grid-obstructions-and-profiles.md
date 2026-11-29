# When row bounds miss a progression-free grid

Write $G(m)$ for the maximum number of points in the integer square $\{0,\ldots,m-1\}^2$ with no nonconstant three-term arithmetic progression in any direction. Write $r(m)$ for the interval maximum, $\delta(m)=G(m)/m^2$ and $\rho(m)=r(m)/m$. These results concern three-term progressions. The asymptotic formula in Erdős #142 remains open. [Problem statement](https://www.erdosproblems.com/142)

## The 7-by-7 test

The exact maximum is 21. The table counts all maximizing grids with positions and orientations distinguished. A line bound fixes the selected lines and maximizes each remaining parallel line separately after ruling out points forbidden by two fixed points. Each entry uses the best choice of the indicated number of lines for that particular grid. The earlier [6-by-6 experiment](Grid-scale.md) suggested that three well-chosen rows might suffice.

| Bound from three rows | Bound from three columns | Bound from four rows | Number of grids |
| ---: | ---: | ---: | ---: |
| 21 | 21 | 21 | 188 |
| 21 | 22 | 21 | 56 |
| 22 | 21 | 21 | 56 |
| 22 | 22 | 21 | 16 |

The search enumerates admissible rows and checks each maximizing grid again using its point coordinates. It uses Python. [Reproduce the count](../work/grid_seven_certificates.py)

## A stripe that stays available in every unfixed row

Take $Q=3^h$ with $h\ge1$. Call a residue red if its least significant nonzero ternary digit is 1. Of the $Q$ residues, $(Q-1)/2$ are red. Negation pairs the nonzero residues according to whether that digit is 1 or 2. Both doubling and negation change a red residue to one whose first nonzero digit is 2.

Given **any** progression-free grid $A$, keep the points $(i,j)$ for which $i+j+b$ is red modulo $Q$. Averaging over the shift $b$ shows that some choice retains at least $(Q-1)|A|/(2Q)$ points. In particular $A$ can be a maximizing grid. Two retained points can never forbid a point with label zero. If the latter were the midpoint, the two red labels would be negatives of each other. If it were an endpoint, one red label would be twice the other. The label is affine, so a vector midpoint equation gives exactly the required residue equation. [Lean proof of the exclusion for every depth and shift](HiddenStripe.lean)

For $Q\mid m$, every row has $m/Q$ available sites in the zero stripe, forming one arithmetic progression of step $Q$. After any choice of $t$ whole rows, the independent-row upper bound on this example is therefore at least $(m-t)r(m/Q)$. Partitioning an interval of length $m$ gives $r(m/Q)\ge r(m)/Q$. If $t\le\theta m$ for fixed $\theta<1$, the normalized bound is at least $(1-\theta)\rho(m)/Q$. For any fixed $Q$ this eventually exceeds $C\rho(m)^{1+\eta}$ for fixed $C,\eta>0$, since $\rho(m)\to0$. Taking $Q$ arbitrarily large first makes the retained fraction arbitrarily close to one half. This rules out a uniform power improvement from that relaxation on all such examples. The examples are subsets of maximizers. The general question for exact maximizers remains separate.

## A restriction on how nearly optimal blocks can fit together

Tile a $qL$-square by $q^2$ blocks of side $L$. Index a block by $b$, with coordinates in $\{0,\ldots,q-1\}^2$. Compare its occupied local positions with a nonempty template $T$. The blocks containing **strictly more than two thirds** of $T$ at the same local coordinates form a progression-free set of block indices. Three equally spaced matching blocks would have a common occupied site in $T$, because their three missing subsets have total size less than $|T|$. Copying this site into the three blocks gives a progression. There are therefore at most $G(q)$ matching blocks. The proof also allows a template to move with the index if the global path of each site is injective and preserves midpoint equations, for example under a fixed affine motion with injective linear part. Two thirds exactly is possible. In three consecutive rows take the respective column sets $\{0,1\},\{1,3\},\{0,3\}$, all from $T=\{0,1,3\}$. Their union as grid points is progression-free. [Lean theorem and sharpness example](GridProfiles.lean)

There is a numerical consequence at every scale. In a 3-by-3 block, let $P$ be the occupied sites and $E$ the four edge centers. Then $2|P|\le8+|P\cap E|$. If the center is empty, each occupied edge center requires a missing incident corner, and each missing corner accounts for at most two edges. If the center is occupied, at most two corners and at most two edge centers can be occupied, by the progressions through the center. Lean also checked all 512 subsets for this inequality. Summing over $q^2$ blocks and applying the bound $G(q)$ separately to each of the four offsets gives
$$
G(3q)\le 4q^2+2G(q).
$$
This finite-block bound alone gives no decay to zero when iterated.

## What failure of the desired upper bound would force

Put $m_j=3^{j^2}$, $L=m_{j-1}$, and $q=m_j/L=3^{2j-1}$. Tiling gives $\delta(m_j)\le\delta(L)$. If the target bound $\delta(m)\le \exp(-c\sqrt{\log m})$ fails for every $c>0$ at arbitrarily large $m$, there is a subsequence along which $-\log\delta(m_j)=o(j)$. To pass between successive scales, cover an arbitrary intermediate square by at most $\lceil m/m_j\rceil^2$ squares of side $m_j$, allowing smaller boundary pieces. This gives $\delta(m)\le4\delta(m_j)$ for $m_j\le m<m_{j+1}$.

The nonnegative logarithms of successive density ratios telescope. Hence for an unbounded sequence of indices $j$ we have $\delta(L)/\delta(m_j)=1+o(1)$. At these indices every maximizing grid satisfies both of the following facts.

* In the contiguous-block partition, all but $o(q^2)$ blocks have at least $(1-\eta)G(L)$ points, for each fixed $\eta>0$. Their total shortfall from capacity is $q^2G(L)-G(m_j)=o(q^2G(L))$.
* The same shortfall identity holds when the two coordinates are grouped by their residues modulo $q$. Each residue pair is an integer grid of side $L$ after translation and division. Its point count is at most $G(L)$. In particular the fraction of empty residue pairs tends to zero. This also excludes a missing stripe of any fixed ternary modulus at these scales.

Now take any collection of templates that covers those dense contiguous blocks, meaning each block matches more than two thirds of at least one template. One template, with any single admissible choice of motion, accounts for at most $G(q)$ indices. Thus the collection needs at least $(1-o(1))/\delta(q)$ templates. This count tends to infinity by the interval-grid comparison and Roth's theorem. [Interval-grid transfer](Grid-scale.md)

## Three different blocks and a quantitative proof target

Define $H(L)$ to be the largest integer $t$ for which three progression-free subsets $X,Y,Z$ of the side-$L$ square each have at least $t$ points, and **no** $x\in X,y\in Y,z\in Z$ satisfy $x+z=2y$. The same local offset in all three layers is a valid match. The corresponding global block indices are distinct, so the resulting global progression is nonconstant. For the maximum defining $H$ it suffices to examine three sets of exactly $t$ points, since deleting points preserves the conditions.

In a $3L$-square, at most six of the nine side-$L$ blocks can have more than $H(L)$ points. Otherwise their indices would contain a nonconstant progression in the 3-by-3 grid, where the maximum is six. The definition of $H(L)$ gives matching local offsets, hence a forbidden global progression. Consequently

$$
G(3L)\le 6G(L)+3H(L).
$$

[Lean checks the full recurrence](GridProfiles.lean) in **grid_mixed_recurrence** for every positive side length. It defines both maxima over finite sets and derives the local compatibility condition from a progression-free grid, by adding the local vector equation to $L$ times the block-index equation. The more general counting step is **mixed_block_bound**.

Let $h_j=1-H(3^j)/G(3^j)$. The recurrence gives $\delta(3^{j+1})\le(1-h_j/3)\delta(3^j)$. Thus **it would suffice to prove** $\sum_{0\le j<J}h_j\ge c\sqrt J$ for all large $J$. Taking products bounds $\delta(3^J)$ by $\exp(-c\sqrt J/3)$. Tiling extends this to all sides, and the interval-grid comparison extends it to the three-term interval problem. A pointwise bound $h_j\ge c/\sqrt j$ for large $j$ would be sufficient but is stronger than this averaged target.

There is a reason to allow small deficits. Behrend-type constructions give $\delta(3^J)\ge\exp(-C\sqrt J)$ via the interval-grid transfer. Combined with the recurrence this proves the **opposite inequality** $\sum_{0\le j<J}h_j=O(\sqrt J)$. In particular a fixed positive deficit at every large scale is impossible. Neither the required lower bound nor an asymptotic for $r_3$ follows from the finite data. [Lower-bound construction](https://arxiv.org/abs/2406.12290)

The [exact three-layer search](../work/grid_mixed_deficit.py) gives $H(3)=5$, $H(4)=8$, and $H(5)=12$, against $G(3)=6$, $G(4)=9$, and $G(5)=16$. It exhausts all larger candidate thresholds and verifies a witness at the attaining threshold. A [second search](../work/grid_profile_triples.py) tested all triples of **exactly maximizing** profiles. The least number of different possible middle sites $y$ is 4, 4, 16, 10, and 9 at sides 3 through 7. At sides 4 and 7 some triples have no common local site, so permitting $x,y,z$ to differ is essential. These numbers are checked by Python.
