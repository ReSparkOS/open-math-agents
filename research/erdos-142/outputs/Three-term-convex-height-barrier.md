# A height barrier on the first ridge of the three-term construction

**LEAN-CHECKED.** Fix the first-ridge parameters $L=11/19$ and
$\delta=149981/1900000$, and write $e$ for the positive trim. For
$e\le10^{-8}$ let $n$ be any nonnegative integer with $3200ne\le1$.
On the full score patch, suppose a bounded base rank $J$ is midpoint
convex on the new odd lift and increases by a factor $q\ge1$ on every
mixed row with an old endpoint and an odd middle. The particular starting
point $A(7/50)$ defined below then satisfies

$$
  q^n J(A(7/50))\le J(A(7/50+32ne))
  \quad\text{if }J(A(7/50))\ge0.
$$

In particular, the positive rank in the existing construction has
$\sup J/\inf J\ge(5/2)^n$, provided the infimum is positive. Equivalently
one may normalize $J(A(7/50))=1$. The bound concerns a ratio, since all
rank inequalities are homogeneous. Taking $e=1/(3200n)$ and letting
integers $n\ge31250$ tend to infinity excludes a polynomial bound in
$1/e$ for that normalized cap. **PROVED ON PAPER** for this last asymptotic
deduction from the checked inequality.

**LEAN-CHECKED.** A second theorem applies directly to physical heights
$V$ on the full score patch. Suppose $V\le B$ on the tile and
$V\le M$ on its old sites. If $V$ satisfies the midpoint inequalities
on all modular rows and $g=V(A(7/50)_{10})-M\ge0$, then
$B-M\ge 2^n g$. Here the subscript denotes the odd lift. In particular
this applies to the existing assembly, whose new values are at least
$2M+3$, with $M\ge0$. An arbitrary redesigned height could give these
old anchors values at or above the starting height. The positive-gap
hypothesis is essential to the conclusion drawn here. Redesigning the heights jointly or changing the set remains open.

## The two rows and the segment

Use base coordinates $(a,h)$ for the point $(1-a,1-L+a+h)$, and let
$H=7/19$, $N=H-2e$, $t\in[7/50,3/20]$, $s=t+32e$.
The two endpoints of a segment are $A(s)=(s,N)$ and
$D(s)=((L+s)/2,N/2-3e)$ in these coordinates. Write

$$
 C_s(v)=\left(s+v(L-s)/2,\;N(1-v/2)-3ev\right),\qquad
 u=2(2t+e-s)/(L-s),\qquad Z=C_s(u).
$$

**LEAN-CHECKED.** The whole segment lies in the odd strip, $0\le u\le1$, and $Z$
also clears the zero-tag score with an extra trim. There is a mixed row
with middle $A(t)_{10}$ and endpoint $Z_{00}$, and a second with
middle $D(s)_{10}$ and endpoint $A(s)_{10}$. The old endpoints, in
ordinary physical coordinates, are

$$
 p_0=(1/2+e/2,\;1/2-b(A(t))+b(Z)/2),\quad
 p_1=(1-L/2,\;1/2-3e),\qquad b(a,h)=L-a-h.
$$

The first row gives $qJ(A(t))\le J(Z)$. Bounded midpoint convexity on
the segment gives $J(Z)\le\max(J(A(s)),J(D(s)))$. The second row gives
$qJ(D(s))\le J(A(s))$. If $J(D(s))$ realizes the maximum, it is
nonnegative whenever $J(A(t))\ge0$. Thus either case gives
$qJ(A(t))\le J(A(s))$. Iteration proves the bound. For physical heights,
the two lifts of $Z$ have equal values by taking either as the midpoint
between two copies of the other. Subtract $M$ and use the same argument
with $q=2$.

The segment maximum requires no regularity beyond an upper bound. For
$g$ bounded above and midpoint convex on $[0,1]$, set
$S=\sup g$, $K=\max(g(0),g(1))$. Write each $v$ as the midpoint
of an endpoint and a point of the interval. This gives $2g(v)\le K+S$;
taking the supremum gives $S\le K$.

## The actual cropped witness at the fixed trim

**COMPUTED.** At $e=10^{-12}$, the included checker reads the rational
coefficients in the original Lean definitions. It asks Z3's exact real
arithmetic solver for counterexamples over the entire real interval of
$t$. Both old points, both top points, the far endpoint, and both lifts of
$Z$ lie in the retained portion of the certified witness
`HorizonGateMass.witness`. The odd segment is covered except possibly
where $x=17/19$, $x=63/76$ or $x+y=101/76$. Each equality occurs
at most once on each segment. Every test returned UNSAT.

**PROVED ON PAPER.** Deleting finitely many interior parameters does not
change the segment maximum for a bounded midpoint-convex function on the
remaining domain, provided both endpoints remain. Here midpoint convexity
is required only for triples that are all in the domain. To see this, write
$T(v)=2v$ on the left half and $T(v)=2v-1$ otherwise. For any $k$,
the set of parameters whose first $k+1$ iterates, counting the starting
point, meet a hole is finite, since any point has at most two preimages.
For all other $v$, iterating the endpoint inequality gives
$g(v)\le K+2^{-k}(B-K)$, where $B$ is any upper bound. For any
remaining interior $t$, choose a sufficiently small positive $h$
for which both $t-h$ and $t+h$ avoid that finite exceptional set.
Their midpoint is $t$; hence the same bound holds at $t$. Let $k$
tend to infinity. In applying the lemma, one may delete the three entire
candidate seam intersections except for the endpoints and the tested
interior point. The retained domain then has finite complement.

Consequently the same fixed-trim obstruction holds if rows are required only
on the certified crop, under the corresponding rank or positive-gap
hypotheses. Only the two displayed old anchors in each step need the bound
$M$. At this fixed trim the exponent is $312{,}500{,}000$. The rank
ratio has binary logarithm at least $413{,}102{,}529.65$, rounded down.
The fixed crop gives one numerical lower bound. The family as the trim
varies was proved on the full score patch.

## Reproduction

Build `RidgeConvexBarrierGeometry.lean`, `RidgeConvexBarrierRows.lean`,
`RidgeConvexBarrier.lean`, and `RidgeConvexBarrierHeight.lean` in this
order after their existing `HorizonRidgeGeometry` dependency, with the
research branch's Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The key declarations are
`RidgeConvexBarrier.rank_iterate`, `RidgeConvexBarrier.height_cap`, and
`RidgeConvexBarrier.fixed_rank`. Their axiom reports contain
`propext`, `Classical.choice`, and `Quot.sound`.

For the crop, install the Python package `z3-solver`, then run
`python ridge_convex_crop_check.py` beside the above files and the original
Lean cell definitions. The checker also accepts their directory as its
first argument. The fixed-crop conclusion combines these nine real
arithmetic checks and the paper lemma about a punctured segment.
