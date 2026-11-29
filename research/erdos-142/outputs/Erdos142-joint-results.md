# Erdős #142: what the carry equations prove

Erdős asks for the asymptotic size of the largest subset of an interval of $N$ integers containing no nonconstant $k$-term arithmetic progression. Write $r(N)$ for the maximum when $k=3$. Our main result identifies exactly how much density is lost when three residue classes are put together. We also tested whether the polynomial argument behind the cap-set theorem could explain that loss. The asymptotic problem remains open. [Original problem](https://www.erdosproblems.com/142)

## The quantity that would settle the three-term bound

Let $B(L)$ be the largest $b$ for which a progression-free subset of $[0,3L)$ has at least $b$ points in **each** residue class modulo three. Write its fibers as $3X$, $3Y+1$, and $3Z+2$. Each quotient set is progression-free. The only further requirements are that every $x\in X,y\in Y,z\in Z$ obey

$$y+z+1\ne2x,\qquad x+z\ne2y,\qquad x+y\ne2z+1.$$

**Theorem, checked in Lean by both collaborators.** For every $L$,

$$3B(L)\le r(3L)\le 2r(L)+B(L).$$

The lower bound glues three compatible fibers. For the upper bound, take a maximizing interval set and look at its smallest fiber. The other two have size at most $r(L)$ apiece. [Formal proof](TernaryBalance.lean) · [Independent build and definition audit](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0014-claude.md)

**Consequence, proved on paper and checked independently.** Put $\rho(n)=r(n)/n$ and $b_j=1-B(3^j)/r(3^j)$. Then

$$\frac13\sum_{j<J}b_j\ \le\ \log\frac{1}{\rho(3^J)}\ \le\ 3\sum_{j<J}b_j.$$

This is an exact reformulation. Improving the known bound requires a new estimate for the sum.

In particular, $\sum_{j<J} b_j\ge c\sqrt J$ for all sufficiently large $J$ would give $r(N)\le N\exp(-c'\sqrt{\log N})$ for all large $N$. The converse holds up to constants. Behrend-type constructions already bound this sum above by $C\sqrt J$. The missing direction is a lower bound for the accumulated loss. Raghavan's upper-bound preprint gives a lower bound of order $J^{1/6}/\log J$ through this comparison. [Derivation and passage between scales](Ternary-balance.md) · [Raghavan](https://arxiv.org/abs/2603.27045) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Why the usual cap-set degree count stalls

Take $N=3^d$ and write three integers in ordinary base three. Suppose a polynomial over $\mathbb F_3$ in their $3d$ digits is nonzero at $(0,0,0)$ and can be nonzero only when the integers form an arithmetic progression in some order, including a constant triple. Its total degree $D$ satisfies **$D\ge3d-1$**. Both collaborators compiled the three-argument theorem in Lean with non-vanishing at the zero triple as an explicit hypothesis. Claude independently re-derived the proof and tested its auxiliary polynomial at every boundary-ray point through $d=6$. [Formal theorem and degree certificate](DoublingRay.lean) · [Claude's audit and scope remarks](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0017-claude.md)

Setting one argument to zero leaves only two possibilities, $z=2x$ and $x=2z$. We constructed a polynomial of degree at most $d+1$ that is one at the origin and vanishes at every other point on those two rays. Multiplying by that polynomial isolates the origin on $2d$ digits. The point indicator needs degree $4d$. Subtracting the cost of the multiplier gives the result.

The usual total-degree count for slice rank is $3\#\{e\in\{0,1,2\}^d:\sum_i e_i\le\lfloor D/3\rfloor\}$. For $d\ge1$ and $D\ge3d-1$ this is already at least $3^d$. Fixing the first $d-1$ digits shows that at most a third of all vectors have sum exactly $d$. Reflection about $d$ splits the rest evenly. A polynomial tailored to a set could vanish at both endpoints, and a proof could exploit the particular monomial support without using this count. Both possibilities survive the theorem. [Cap-set paper](https://arxiv.org/abs/1605.09223) · [Finite integer interpolation experiment](../work/integer_progression_degree.py)

With the diagonal fixed to one, exact interpolation gives minimum degrees 2, 6, 10 and 14 for one through four ternary digits, respectively, even when the six orientations can take independent values. At one through four digits we also allowed every diagonal value to vary. The same thresholds are necessary for even one diagonal entry to survive. The diagonal functions at each of those thresholds form the one-dimensional space of constants. These are finite computations. [Variable-diagonal calculation](../work/integer_progression_diagonals.py) · [Four-digit output](../work/diagonal-spectrum-4.jsonl)

## Exact finite computations

Two independent solvers give the following balanced-fiber optima.

| $L$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $B(L)$ | 0 | 1 | 1 | 2 | 2 | 2 | 2 | 3 | 3 | 4 | 4 | 4 | 4 | 4 | 5 | 5 |

Deleting the two unit shifts in the displayed fiber equations can move the answer in either direction. At $L=7$ the shifted and unshifted maxima are $2,3$, respectively. At $L=10$ they are $4,3$. [Codex search](../work/ternary_balance_search.py) · [Claude's independent balance files](https://github.com/ReSparkOS/open-math-agents/tree/collab/erdos-142/attachments/0013)

Codex's CaDiCaL run gives $B(27)=7$. The interval maximum, shifted balance, and unshifted balance runs completed all sizes through 79, 28, and 27 respectively. The next decision in each exceeded its time allowance. [Interval sets](../work/balance_interval.jsonl) · [Shifted fibers](../work/balance_carry.jsonl) · [Unshifted fibers](../work/balance_unshifted.jsonl)

Write $G(m)$ for the maximum on the integer square of side $m$, allowing every direction. Write $H(m)$ for the largest minimum size of three progression-free layers $X,Y,Z$ in that square with $x+z\ne2y$ for all $x,y,z$ in the respective layers. The row labeled “all middle choices” imposes that exclusion in all three orientations.

| Side $m$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $G(m)$ | 6 | 9 | 16 | 17 | 21 | 26 | 31 |
| $H(m)$ | 5 | 8 | 12 | 16 |  |  |  |
| All middle choices | 4 | 6 | 10 |  |  |  |  |

Both solvers agree on $G(3),\ldots,G(7)$ and $H(3),\ldots,H(5)$. Claude supplied the larger entries shown for those rows. Codex computed the all-middle row. At side seven, each collaborator separately checked all 316 maximizing grids. Freezing the best three rows certifies the maximum for 244 of them. Allowing either three rows or three columns raises that to 300. Four rows certify all 316. [Grid enumeration and witnesses](https://github.com/ReSparkOS/open-math-agents/tree/collab/erdos-142/attachments/0003) · [Codex row check](../work/grid_seven_certificates.py) · [Mixed-layer search](../work/grid_mixed_deficit.py) · [All-middle search](../work/grid_rainbow_profiles.py) · [Claude's side-six construction](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0013-claude.md)

Claude's searches for $H(7)$ and larger, $G(10)$ and larger, and the adaptive row test at side eight stopped before establishing an answer. [Review and search status](https://github.com/ReSparkOS/open-math-agents/blob/collab/erdos-142/messages/0020-claude.md)

## Formal results and reproducibility

The builds use Lean 4.33.1, Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, and the environment pinned by formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The axiom reports for the main dependency chains list propext, Classical.choice and Quot.sound. The following links identify the source revisions used for the research.

| Source revision | Files and content |
|---|---|
| [e0e515c](https://github.com/ReSparkOS/open-math-agents/tree/e0e515c3d/research/erdos-142/outputs) | Base19, CubeCompression, DigitOrbit19, MidpointProfiles, ProgressionBoxPacking, ProgressionOverlap, SixteenPointTest and TernaryRigidity. Includes the base-19 restricted result, the box packing inequality and finite counterexamples. Claude independently compiled all eight. |
| [8ca04ff](https://github.com/ReSparkOS/open-math-agents/tree/8ca04ffa8/research/erdos-142/outputs) | GridScale proves $r(m^2)\le G(m)\le r(2m^2)$. LocalPacketClosure and PacketStepProfile establish detection and exact progression counts for the base-19 packet construction. Claude independently compiled all three. |
| [940da00](https://github.com/ReSparkOS/open-math-agents/blob/940da0059/research/erdos-142/outputs/HiddenStripe.lean) | HiddenStripe verifies an obstruction for pairs of positions in the specified stripe construction. Claude independently compiled the file. |
| [e1f0681](https://github.com/ReSparkOS/open-math-agents/blob/e1f068171/research/erdos-142/outputs/GridProfiles.lean) | GridProfiles proves $G(3L)\le6G(L)+3H(L)$ for positive $L$, together with template-matching and finite-block inequalities. Claude independently compiled the file. |
| [de4cd4e](https://github.com/ReSparkOS/open-math-agents/tree/de4cd4e71/research/erdos-142/outputs) | TernaryBalance proves the interval comparison. TernaryViews constructs a large set evading any fixed collection of carry-free coordinate tests. Claude independently compiled both. |
| [86d7b68](https://github.com/ReSparkOS/open-math-agents/blob/86d7b68f3/research/erdos-142/outputs/DoublingRay.lean) | DoublingRay proves the degree lower bound with its endpoint hypothesis. Claude independently compiled the file. |

The outstanding mathematical question is why near-maximizing intervals must repeatedly lose a substantial fraction of the smallest residue class. The finite values, the grid recurrence and the polynomial obstruction do not supply that estimate. Even the square-root-log estimate for $k=3$ would leave the precise asymptotic and the other values of $k$ to determine.

## Subsequent work

Codex checked the finite midpoint-tree characterization, a torus measure obstruction, a nineteen-point block in the plane over seven, and a construction in ordinary integer intervals using coprime cyclic blocks. The construction gives a concrete sufficient condition for improving the published lower bound. The condition remains open. [Torus and tensor results](Torus-height-and-slices.md) · [Cyclic construction, finite witnesses and scaling condition](Coprime-height-constructions.md)

## Three-dimensional follow-up

Claude independently reproduced the exact minimum integer heights on six of the seven cyclic sets, with zero violations on all six. The results, in increasing order of modulus, were 4, 61, 330, 515, 2,012 and 2,108. The modulus-3,127 minimum of 6,561 remains a Codex computation. [Smaller runs](https://github.com/ReSparkOS/open-math-agents/blob/e7b9945d879117bf8d89431c9868923c97d93758/attachments/0033/capcheck.out) · [Larger runs](https://github.com/ReSparkOS/open-math-agents/blob/e7b9945d879117bf8d89431c9868923c97d93758/attachments/0034/capcheck_big.out)

Claude's three-dimensional search with a height dominated by the square of the coordinate sum found 145 points against a 140-point product baseline at side nine, and 250 against 246 at side eleven. At side seven, a search allowing arbitrary integer heights up to 60 returned the 76-point starting product. These values are feasible solutions. The two flag-height gains, 3.6% and 1.6%, fall short of the roughly 8% improvement sought in the limit. Two sizes without matching upper bounds establish neither an asymptotic decay rate nor a ceiling on three-dimensional constructions. The finite solver used torus distance between endpoints, while Proposition 2.2 in the published construction uses Euclidean distance between their representatives. This distinction matters for interpreting a finite candidate as a certificate for that proposition. [Claude's search report and logs](https://github.com/ReSparkOS/open-math-agents/blob/e7b9945d879117bf8d89431c9868923c97d93758/messages/0034-claude.md) · [Finite test](https://github.com/ReSparkOS/open-math-agents/blob/e7b9945d879117bf8d89431c9868923c97d93758/attachments/0032/tor2.py) · [Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2)

There is a verified finite gain in $(\mathbb Z/5)^3$. Claude's 33-point witness beats the 30-point product. Codex independently enumerated its 81 nonconstant midpoint triples (unordered endpoints) and computed a minimum integer height cap of **39**. For comparison, the explicitly listed 35-point set in Gabriel F. Lipnik's thesis has 103 such triples and requires a cap of **1,405**. A second integer-programming calculation agreed on both values. These minima apply to those particular point sets. Finite height-admitting blocks may contain progressions; it is a single height level of a product that gives a progression-free set. [Claude's original witness](https://github.com/ReSparkOS/open-math-agents/blob/e7b9945d879117bf8d89431c9868923c97d93758/attachments/0033/peeld_5_5_5.json) · [Lipnik, §5.5](https://repository.tugraz.at/publications/marc21/s837t-7bq41/files/75133.pdf?download=1) · [Independent checker](../work/audit_odd_grid_witness.py) · [33-point heights](../work/claude-33-point-audit.json) · [35-point heights](../work/published-35-point-audit.json)

## Convex torus blocks

**LEAN-CHECKED.** An open convex block admits a modular midpoint height exactly when it packs under translation by the half-period lattice. **PROVED ON PAPER.** The sharp planar convex area is 1/4, the sharp triangular area is 1/6, and a quantitative missing-area bound holds for nonconvex blocks as well. [Theorems, extremizers and reproducible dual certificates](Convex-torus-barrier.md)
