# Packing tests on every arithmetic window

For a finite set $C$ of integers and a window $a+s\{0,\ldots,L-1\}$ with $s>0$, let $W=\{j:0\le j<L,\ a+sj\in C\}$. For a list of positive integer steps $h_1,\ldots,h_r$, let $X_W$ count starts $b$ for which $b+\sum_{i\in I}h_i\in W$ for every subset $I$ of the step labels. The labels can have repeated values.

Say $C$ passes the tests from length seven if for **every** such window of length $L\ge7$ and every step list,

$$
3^r X_W\le L+\sum_i h_i.
$$

Every three-term-progression-free set passes, by the [packing theorem](ProgressionBoxPacking.lean). The empty step list is allowed and simply tests $|W|\le L$.

## A construction preserved by every test

**Theorem.** If $C$ passes the tests from length seven, then $A=19C+\{0,1,2\}$ also passes. The multiplier $19$ is the smallest integer $p\ge2$ for which this implication holds for all $C$.

**Proof.** First, $C$ has no four-term arithmetic progression. Four consecutive occupied sites in a normalized seven-site window would allow a cube with three repeated unit steps, violating $27\le7+3$.

Consider an arithmetic window in $A$ of length $L\ge7$ and stride $s$. If $19\mid s$, its sites share a low digit modulo $19$. Either it is empty in $A$ or its occupied pattern is a window in $C$ with stride $s/19$, so the test holds. Otherwise $s$ permutes the residues modulo $19$. If $L<19$ at most three sites can be occupied. A set of at most three sites has at most two starts in one direction, at most one in two directions, and none in three or more directions. Indeed the increasing path of partial sums has at least $r+1$ distinct sites, and in dimension two a three-site path determines its start uniquely. The bounds for $r=1,2$ follow from $6\le L+1$ and $9\le L+2$.

Suppose now $L\ge19$ and a cube occurs. Split its directions into those divisible by $19$, called longitudinal, and the other $t$ directions. Write $Q=\sum_{19\mid h_i}h_i/19$ and $\tau=\sum_{19\nmid h_i}h_i$. The number of longitudinal directions is $z$. In any occurrence, moving along one of the other directions changes its low digit by the unique integer $e_i\in[-2,2]$ congruent to $sh_i$ modulo $19$. This integer is nonzero and independent of the start and all other coordinates. The range of subset sums of these changes has width $\sum|e_i|$, since one can choose all the negative changes or all the positive changes. All resulting digits lie among $0,1,2$. Consequently $t\le2$ and the starting low digit has at most $3-t$ choices. Because $s$ is invertible modulo $19$, this leaves at most $3-t$ starting residue classes in normalized window coordinates.

Restrict to any one such residue class. It has at most $m=\lceil L/19\rceil$ sites, and the high digits there lie in a window in $C$ with stride $s$. Each surviving start yields a longitudinal cube with steps $h_i/19$ in this window. Extend the window to $\max(7,m)$ sites if necessary. The test for $C$ gives, with $K=3^t(3-t)$,

$$
3^{z+t}X_W\le K\big(\max(7,m)+Q\big).
$$

Here $K$ is $3,6,$ or $9$ for $t=0,1,2$ respectively. We check the short-scale losses in this estimate explicitly.

- If $Q=0$, simply count at most $m$ sites in each starting residue class. Then $3^rX_W\le9m\le L$ for $L\ge19$. When $m\ge2$, use $L\ge19(m-1)+1$.
- If $Q=1$, there is exactly one longitudinal direction of size $19$. In each starting residue class, starts are bounded by the number of adjacent occupied pairs on at most $m$ sites. Every consecutive occupied run has length at most three by the four-term observation. A run of $j\le3$ sites contributes $j-1\le2j/3$ pairs. Thus $3^rX_W\le 2Km\le18m\le L+19$.
- If $Q\ge2$ and $m\ge7$, the displayed estimate is at most $L+19Q$ since $9m\le L$. For $m<7$ use $K(7+Q)$. A cube fits only if $L\ge19Q+\tau+1$. Thus the allowed right-hand side is at least $38Q+2\tau+1$. When $t\le1$, $K\le6$ and $6(7+Q)\le38Q+1$. When $t=2$, $\tau\ge2$ and $9(7+Q)\le38Q+5$ for $Q\ge2$.

For sharpness, $C=\{0,1,2\}$ passes all the tests from length seven by the three-site observation, in every window. For $2\le p<19$, $pC+\{0,1,2\}$ contains the cube at zero with steps $1,1,p,p$. It lies in a window of length $2p+3\ge7$ and requires $81\le4p+5$, which fails. This also gives equality at $p=19$. ∎

## How far can a passing set be from progression-free?

**For every $\delta>0$ with $\delta\le1$, there are arbitrarily large passing sets $A$ for which every progression-free subset has size less than $\delta |A|$.** They can be chosen to have size at least $c_\delta r_3(N)$ in an interval of length $N$, for a positive constant $c_\delta$ independent of $N$.

Choose $d$ large enough for the density Hales–Jewett theorem with alphabet $\{0,1,2\}$ and density $\delta$. Let $D_d$ consist of all length-$d$ base-19 words on these three digits. Every subset comprising at least a $\delta$ fraction of these words contains a combinatorial line. Its variable positions take the same digit simultaneously, so in integer coordinates the line is a nonconstant three-term arithmetic progression. [Density Hales–Jewett theorem](https://annals.math.princeton.edu/2012/175-3/p06)

For any $M\ge1$, choose a largest progression-free $C\subseteq\{0,\ldots,M-1\}$. Iterating the theorem $d$ times gives a passing set $A=19^d C+D_d$. Different high digits give disjoint copies of $D_d$. Any subset taking at least a $\delta$ fraction of $A$ takes that fraction in one copy, and so contains a progression. With $N=19^d M$, $|A|=3^d r_3(M)$, while partition into intervals of length $M$ gives $r_3(N)\le19^d r_3(M)$. Hence $c_\delta=(3/19)^d$ suffices.

The length cutoff is sharp for this conclusion. A set containing any progression $x,x+h,x+2h$ fails the test in the six-site window starting at $x$ with stride $h$ and repeated normalized steps $1,1$, because $9>6+2$. Windows are taken in the integer line, including windows extending beyond the containing interval.

These examples rule out recovering a fixed proportion of progression-free points from the numerical packing tests beginning at length seven, even when every arithmetic window is tested. They do not determine the extremal size of the passing sets or improve the known asymptotic estimates for $r_3(N)$.
