# An exact area cost for exchanging points in the period-five windows

**LEAN-CHECKED.** Let $B$ be the previously certified zero-tag region of physical area $89918748191/16080000000000$. Define $W_i=B+(i/5,0)$ for $i=1,2,3$, and let $P=W_1\cup W_2\cup W_3$. Every measurable set $S$ admitting a real midpoint height satisfies
$$|B\cap S|\le |P\setminus S|\le |T\setminus S|,$$
where $T$ is the original flat tile and vertical bars denote planar Lebesgue area. Thus placing area $a$ in $B$ costs at least area $a$ of original points inside the three partner windows, even if other parts of the original tile are also changed. [Formal exchange inequalities](FlatFiveExchange.lean) · [Region and exact area](FlatFiveArea.lean)

**LEAN-CHECKED.** The sharp local occupancy bound is
$$|(B\cup P)\cap S|\le 3|B|
=\frac{89918748191}{5360000000000}.$$
The original tile attains equality. It contains every point of the three partner windows and admits the certified height. Within any individual partner window there may be different ways to pay for an insertion; the inequality counts their total area. It places no restriction on gains unrelated to these four windows. [Exact local maximum](FlatFiveExchange.lean) · [Baseline height](FlatCornerTile.lean)

**LEAN-CHECKED.** For each $p\in B\cap S$, the four physical points $p,p+(1/5,0),p+(2/5,0),p+(3/5,0)$ cannot all be in $S$. Their four midpoint inequalities sum to $0\ge2/5$. Choose the first missing partner. Translation preserves area inside each of the three resulting classes. Their images are disjoint because $B$ has horizontal coordinates strictly between $3/10$ and $2/5$, an interval narrower than the $1/5$ spacing. Equivalently, the inverse images of the three missing parts cover $B\cap S$, and the missing parts lie in disjoint windows. The formal proof uses this latter formulation, which also applies to countably many measure-preserving maps. Adding $|P\cap S|$ on both sides gives the local occupancy bound. [Four physical inequalities](FlatFiveRegion.lean) · [Kernel transcript](../work/phase29_patterns_five_exchange_lean.log)
