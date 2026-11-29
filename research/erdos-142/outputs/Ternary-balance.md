# What a ternary carry changes in the three-term problem

Let $r(n)$ be the maximum size of a subset of $\{0,\ldots,n-1\}$ with no nonconstant three-term progression, and write $\rho(n)=r(n)/n$ for $n>0$.

## A two-sided comparison with the interval maximum

Split an interval of length $3L$ into its residue classes. Write the retained points as $3a$, $3b+1$, and $3c+2$, with quotient sets $X,Y,Z$ inside $\{0,\ldots,L-1\}$. The union is progression-free precisely when each fiber is progression-free and, for every $a\in X,b\in Y,c\in Z$,

$$
b+c+1\ne 2a,\qquad a+c\ne 2b,\qquad a+b\ne 2c+1.
$$

This follows by taking an integer midpoint equation modulo three. Either all residues agree or all three occur. Substitution gives the three displayed conditions, including the two shifts by one.

Define $B(L)$ as the largest attainable minimum of $|X|,|Y|,|Z|$ under these conditions. Then

$$
3B(L)\le r(3L)\le 2r(L)+B(L).
$$

For the lower bound glue an optimal triple. For the upper bound split a true interval maximizer. Its smallest fiber has size at most $B(L)$ and either other fiber has size at most $r(L)$. Both inequalities, the precise mixed equations, and the extremal definitions are [checked in Lean](TernaryBalance.lean).

Put $b(L)=1-B(L)/r(L)$ for positive $L$. It follows that

$$
\tfrac13 b(L)\le 1-\rho(3L)/\rho(L)\le b(L).
$$

The ratio $\rho(3L)/\rho(L)$ lies between $1/3$ and $1$ by monotonicity and interval tiling. Since $1-u\le-\log u\le3(1-u)$ on that interval, telescoping gives

$$
\tfrac13\sum_{j=0}^{J-1} b(3^j)
\ \le\ \log\!\big(1/\rho(3^J)\big)\
\le\ 3\sum_{j=0}^{J-1} b(3^j).
$$

Thus a square-root lower bound on this sum and a square-root-log upper bound on the density are equivalent up to absolute constants. For lengths between successive powers use $\rho(n)\le 2\rho(3^J)$ when $3^J\le n<3^{J+1}$, by covering with intervals of length $3^J$. For this particular statistic the known upper bound of Raghavan implies a cumulative deficit of order at least $J^{1/6}/\log J$, while Behrend-type constructions bound it above by order $\sqrt J$. The improvement to a lower bound of order $\sqrt J$ remains open. [Upper-bound preprint](https://arxiv.org/abs/2603.27045) · [Lower-bound construction](https://arxiv.org/abs/2406.12290)

The unshifted variant forbids an ordinary mixed midpoint in every choice of middle fiber. The shifts can move the optimum in either direction. At $L=7$ the shifted and unshifted optima are 2 and 3. At $L=10$ they are 4 and 3. These are finite solver results. [Reproduction script](../work/ternary_balance_search.py)

## Why a few carry-free digit tests miss large sets

The integer grid $\{0,1,2\}^d$ with coordinatewise three-term progressions is the Moser cube. Along a nonconstant such progression, the endpoints have equal counts of digit 1 and the middle has strictly more. A changing coordinate is $(0,1,2)$ or $(2,1,0)$. A constant coordinate contributes equally to all three. [Polymath's Moser numbers paper](https://arxiv.org/abs/1002.0374)

Fix any $K$ bijections from a set of $N=3^d$ positions into the ternary cube. Color a position by its vector of $K$ counts. The largest color class has at least $N/(d+1)^K$ points and contains no nonconstant coordinatewise progression in **any** of the chosen representations. [Lean proof of the simultaneous counting bound](TernaryViews.lean)

Consequently, to force the target $N\exp(-c\sqrt{\log N})$ solely by testing carry-free progressions in a preassigned family of representations would require at least order $\sqrt d/\log(d+1)$ representations. The argument allows arbitrary bijections. It does not address a representation selected after inspecting the set or a proof that uses carry equations alongside the tests. A color class may contain ordinary integer progressions.

## A check on the convex-layer suggestion

In the earlier square experiment let all three choices of middle layer be forbidden at once. If a single real height assigned to each profile had to be strictly greater than the average of the two outer heights whenever a triple is separated, the three strict inequalities for such a cycle would contradict one another. A universal cycle example comes from any progression-free set of $G$ points. Omit each point from exactly one of three profiles, balancing the omissions. The resulting profiles have at least $\lfloor2G/3\rfloor$ points each. Any mixed progression would have to be constant and no point appears in every profile.

At sides 3, 4 and 5 this construction attains the full three-orientation maxima of 4, 6 and 10. The respective one-orientation maxima are 5, 8 and 12. The complete searches at these sizes establish a distinction between the two constraints. They leave open whether a height description might apply to a narrower class of almost-optimal profiles. [Three-orientation search](../work/grid_rainbow_profiles.py) · [One-orientation search](../work/grid_mixed_deficit.py)
