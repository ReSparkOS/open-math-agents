# An integer progression-free set whose ternary cap models are all constant

In $\mathbb F_3^n$, a cap set is a set with no three distinct points in arithmetic progression. Cap sets satisfy a strong exponential size bound. One possible route toward Erdős #142 is to transport a progression-free integer set into a cap set while preserving its addition relations. The following examples show a limitation of this route. [Ellenberg and Gijswijt, *On large subsets of $\mathbb F_q^n$ with no three-term arithmetic progression*](https://arxiv.org/abs/1605.09223)

## Seven integers

Take $S=\{0,1,3,8,9,12,14\}$. It has no nonconstant three-term arithmetic progression. Let $f:S\to\mathbb F_3^n$ preserve equalities of two sums: whenever $a+b=c+d$ in $S$, require $f(a)+f(b)=f(c)+f(d)$. If its image is a cap set, **$f$ is constant**.

Write $u_i=f(i)$. The set has the four addition relations

$$
0+9=1+8,\qquad 0+12=3+9,\qquad 3+14=8+9,\qquad 1+14=3+12.
$$

Adding the second and third image equalities and subtracting the first gives

$$
u_1+u_{12}+u_{14}=3u_9=0.
$$

Three points summing to zero in a cap set in characteristic three must all agree. Write their common value as $t$. The fourth relation now gives $u_3=t$, the second gives $u_0=u_9$, and the third gives $u_8+u_0=2u_3$. The cap property gives $u_8=u_0=u_3$. This accounts for all seven points. The argument works in any abelian group with $3x=0$ for all $x$.

## The same obstruction at a fixed fraction of the true maximum

For any $L\ge1$ choose a largest three-term-progression-free set $C\subseteq\{0,\ldots,L-1\}$, set $m=28L$, and form

$$
A=\{s(m+c):s\in S,\ c\in C\}\subseteq\{0,\ldots,406L-1\}.
$$

Every dilated copy $(m+c)S$ contains zero. Any sum-preserving map from $A$ into a ternary cap set must therefore take its value at zero everywhere on $A$.

To check that $A$ itself is progression-free, write a midpoint equation in high and low parts. The high digits are the seed values; the low parts have the form $sc$ and are strictly smaller than $14L$. The sum of two low parts is strictly smaller than $m$, so the high digits satisfy the same midpoint equation and must agree. If the common high digit is positive, cancel it to obtain a midpoint equation in $C$. If it is zero, all three original points are zero.

The six nonzero high digits contribute $6r_3(L)$ different positive points. Partitioning an interval of length $406L$ into $406$ intervals of length $L$ gives $r_3(406L)\le406r_3(L)$. Consequently

$$
|A|\ge \frac{3}{203}\,r_3(406L).
$$

## What if we select a subset first?

Fix any desired retained proportion $0<\delta\le1$. There are progression-free integer sets $A$ for which **every** $B\subseteq A$ of size at least $\delta |A|$ fails to admit an injective map into a ternary cap set preserving all its two-sum equalities. Such $A$ can still reach a positive fraction of the true maximum, where the fraction now depends on $\delta$.

Choose $d$ large enough for the density Hales–Jewett theorem on a seven-letter alphabet at density $\delta$. Encode words $(s_0,\ldots,s_{d-1})\in S^d$ by $\sum_{i=0}^{d-1}29^i s_i$ and call the resulting set $V$. Its $7^d$ elements are distinct. It is progression-free since sums of two digits are at most $28$ and can be compared digit by digit without carries. Every subset of $V$ of relative size at least $\delta$ contains a combinatorial line. In that line some nonempty set of digit positions all vary together through $S$, so its seven integers form an affine copy $a+hS$ with $h>0$. The seed argument forces any sum-preserving map into a cap set to collapse that line. [Density Hales–Jewett theorem, Polymath](https://annals.math.princeton.edu/2012/175-3/p06)

For arbitrary $L\ge1$ and an extremal $C\subseteq\{0,\ldots,L-1\}$ as before, take $A=\{2L v+c:v\in V,\ c\in C\}$. It has $7^d r_3(L)$ elements and is progression-free by comparison of low and high parts. Since $\max V=(29^d-1)/2$, it fits in an interval of length $N=29^dL$. Partitioning that interval into blocks of length $L$ gives $|A|\ge(7/29)^d r_3(N)$. Any $B$ of the stated size has density at least $\delta$ on at least one fixed-$c$ copy of $V$. That copy supplies the required line.

The [Lean proof](TernaryRigidity.lean) verifies the seven-point argument, collapse on affine copies, and the glued construction reaching $3/203$ of the optimum. The subset result is the written deduction above using density Hales–Jewett. The argument leaves open approaches preserving fewer relations or exploiting additional properties of exact extremizers. It supplies no new asymptotic formula for $r_3(N)$.

## Applying slice rank directly to integer midpoints

One can also check the corresponding tensor argument without going through a cap model. On an ordered set of $N$ integers, take any three-index array over a field whose entries vanish unless $x+z=2y$ in the integers, with every diagonal entry $T(i,i,i)$ nonzero. Its slice rank is exactly $N$. This is an application of the order argument for slice rank. [Sawin and Tao, *Notes on the “slice rank” of tensors*](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/)

For completeness, a slice is an array such as $f(x)g(y,z)$, with either of the other two choices of the singled-out variable also allowed. Suppose a decomposition uses fewer than $N$ slices in total. In each coordinate space impose the linear equations that kill all the one-variable factors assigned to that coordinate. The resulting three subspaces have total codimension less than $N$, and the trilinear form vanishes on their product. Take echelon bases in each space, using the greatest nonzero coordinate as pivot for $x,z$ and the least for $y$. Fewer than $N$ pivots are missing in total, so some index $i$ is a pivot in all three spaces. Evaluate at three such basis vectors. A contributing triple must have $x,z\le i$ and $y\ge i$; the integer midpoint equation then forces $x=y=z=i$. This one contribution is nonzero, a contradiction. Slicing by each $x$ gives the converse bound $N$.

Thus assigning weights to genuine integer midpoint triples on the full interval cannot reduce this slice rank. Any improvement by this method would need a different array, for instance one incorporating information specific to the set being bounded.
