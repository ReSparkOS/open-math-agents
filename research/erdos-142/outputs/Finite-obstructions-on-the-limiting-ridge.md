# How much of the limiting ridge must a bounded height lose?

**PROVED ON PAPER, with exact geometry checks.** Let $S_0$ be the *single open planar set* obtained by setting the geometric trim to zero in the first-ridge score patch at $L=11/19$ and $\delta=149981/1900000$. Let $D\subseteq S_0$ be measurable. Suppose $S_0\setminus D$ admits a height in $[0,B]$ whose midpoint gain is at least the ordinary squared endpoint distance on every modular row. For all sufficiently large $B$,

$$
 |D| \gg \frac{1}{(\log B)^3\log\log B}.
$$

The cutoff-free version below gives explicit constants. The earlier [unrestricted height barrier](Three-term-unrestricted-height-barrier.md) ruled out bounded heights after zero-area deletions. Here the positive lower bound applies to deletions of any shape. It concerns this particular ridge. The exponent and the optimum area cost are open.

**PROVED ON PAPER.** On every sufficiently fine grid of power-of-two side $Q$, the full intersection with $S_0$ forces height range $\exp(\Omega(Q))$. This holds both for the squared-chord convention and for heights normalized to gain at least one on distinct-endpoint rows and at least zero on all other rows. Each finite intersection does admit a bounded squared-chord height, by the compact-subset argument in the earlier barrier. The result quantifies its minimum cost.

## A finite obstruction at every length

**PROVED ON PAPER.** For an integer $n\ge1$, let $q=2^\ell$ be the smallest power of two at least $4096\max(100000,3200n)$. Put $e=4096/q$ and $h=1/q$. There is a list of at most
$$
 M_n=20+n(25\ell+80)
$$
sites on the $q$-grid, all in $S_0$. Every common translation in $[-e/200,e/200]^2$ stays in $S_0$ without wrapping. On each translate the squared-chord height cap is at least $(20/7)^n/8$. For the unit-gap convention the cap is at least $(20/7)^n/2$.

**COMPUTED, exact real arithmetic.** The [geometry checker](ridge_finite_support_geometry.py) checks 34 facts over all $0<e\le10^{-5}$ and $7/50\le t\le3/20$, including the full $e/100$ coordinate neighborhood of each original tree point, anchor, rectangle, odd segment and interior zero lift. It also checks the reflection and endpoint identities used below. It uses the rational definitions of $S_0$ in [the anchor checker](ridge_anchor_check.py).

**PROVED ON PAPER.** Start with the [20-point tree](ridge_anchor_tree.json). Round its seed down to the $q$-grid and translate its other sites by the same amount. The three initial sites have one common height $K$ by the rows with repeated endpoints. The other 17 are bounded above by $K$ successively by their midpoint rows. For an anchor $p$, its tree endpoint $v$ and its reflected endpoint $w=2p-v$ will give $H(p)\le K-c$, with $c=1/8$ for squared chords and $c=1/2$ for unit gaps. Here is how to obtain that bound using only finitely many rows.

At each step let $s=t+32e$, starting at $t=7/50$. In the original geometry let $A,A',F$ denote the top sites at $t,s$ and the far endpoint of the segment starting at $A'$. The odd interior point lies at fraction $u=2(2t+e-s)/(L-s)$ along $A'F$. For each of $A,A',F$, take the four grid points with each coordinate either its lower grid rounding or one grid step above that rounding. Every point of a cluster is within $h$ in each coordinate of its center.

Put $u'=\lfloor qu\rfloor/q\ge3/5$. Start at the lower rounding of $A'$. Read the $\ell$ bits of $qu'$ from least to most significant. At each bit select a point in the $A'$ or $F$ cluster according as the bit is zero or one. Select the unique point of the same coordinate parities as the current point in integer grid units. Take their midpoint. Every midpoint is exactly on the original grid. Its deviation from the corresponding point of the true segment is at most $h$ by induction. The final point $Z_1$ is within $2h$ of the original odd interior point. It has weight $u'$ on the far cluster. The translated lift $Z_0=Z_1-(1/2,0)$ has the same height.

For each current top site $X$ use the old anchor $2X-Z_0-(1,0)$. For each far site $Y$ use $2Y-A'_0$, where $A'_0$ is the lower rounding of $A'$. These anchors move at most $4h$ from the original ones. Each reflected point $w$ moves by at most $9h$. The verified margins exceed $e/100>10h$, so $w$ is inside its snapped tree rectangle and its vertical separation from $v$ is at least $1/2$. Each rectangle side is a power-of-two number of grid steps. Bisection on its two vertical edges, then on the horizontal through $w$, bounds $H(w)$ by $K$ in at most $3\ell$ midpoint queries. The row $v,p,w$ gives the claimed anchor bound. The largest displacement needed for membership, including the common translation, is at most $10h+e/200<e/100$.

Subtract $K-c$ from all heights and let $T_j$ be the maximum on the current top cluster. At the start one of these sites is a seed, so $T_0\ge c$. The mixed row through each far site bounds its shifted height by $T_{j+1}/2$. Weighted bisection up to $Z_1$, the tie to $Z_0$ and the mixed row through a maximizing current top give
$$
  2T_j\le (1-u'/2)T_{j+1}.
$$
Every step multiplies the positive excess by at least $20/7$. At least one old anchor has nonnegative unshifted height, so $K-c\ge0$ and the cap bounds $T_n$. Each step uses at most twelve cluster sites, $\ell+2$ interpolation and lift sites, and eight anchors with at most $3(\ell+2)+2$ sites apiece. This is within the stated $M_n$.

**PROVED ON PAPER.** Whenever $B<(20/7)^n/8$, every allowed translation hits $D$ at one of the listed sites. The translations killed by a single site have area at most $|D|$. Consequently
$$
 |D|\ \ge\ \frac{(e/100)^2}{M_n}.
$$
Taking the first $n$ with $(20/7)^n>8B$ gives the logarithmic rate. For example at $B=2^{967}$ take $n=641$, giving $|D|\ge1/25514167322542080000000$. This is a small lower bound. For the grid conclusion take $n=\lfloor Q/(4096\cdot3200)\rfloor$. For sufficiently large dyadic $Q$ the certificate grid divides $Q$, so all the listed rows embed exactly.

## The checkable dual

**COMPUTED.** The [64-step certificate](ridge_finite_support_64.json.gz) contains 8,658 sites in a grid of side $2^{30}$, 8,722 rows and 8,578 positive weights. Add the weighted rows. If $c_i$ is the signed load at site $i$, a height in $[0,B]$ can contribute at most $B\sum_i\max(c_i,0)$. Dividing the weighted right-hand side by this sum proves a physical cap above $10^{30}$ and a unit-gap cap above $10^{31}$. The checker verifies all midpoint identities, exact open-set memberships and loads. A second replay uses only the raw rows and the weaker factor two at each step.

**LEAN-CHECKED.** [RidgeFiniteSupport.lean](RidgeFiniteSupport.lean) proves weighted bisection, the factor $20/7$, its iteration, the general dual inequality and the area union bound on planar translations. All five axiom reports use only the standard three axioms in Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The construction, snapping estimates and identification of these abstract lemmas with the ridge use the paper proof and exact-arithmetic checkers.

Run these commands from the research outputs directory. The first three use standard Python. The final command requires the `z3-solver` package.

    python ridge_finite_support_referee.py ridge_finite_support_64.json.gz
    python ridge_finite_support.py 16 --output witness16.json
    python ridge_finite_support_referee.py witness16.json
    python ridge_finite_support_geometry.py
