# The cost of filling a second dimension

Let $r(m)$ be the largest size of a subset of $\{0,\ldots,m-1\}$ with no nonconstant three-term arithmetic progression. Let $G(m)$ be the corresponding maximum on the integer square of side $m$, where all directions count. For $m\ge1$,

$$
r(m^2)\le G(m)\le r(2m^2)\le 2r(m^2).
$$

Writing each integer $n<m^2$ as $mi+j$ with $0\le i,j<m$ transfers an interval example to the square. A vector progression in the square would give a progression of integers. In reverse, encode a point $(i,j)$ as $2mi+j$. In a midpoint equation the two column digits on either side sum to less than $2m$, so there is no carry. The two coordinates must each obey the midpoint equation. Lean checks these two size-preserving transfers in [GridScale.lean](GridScale.lean). Splitting the longer interval into two equal intervals gives the final inequality.

## A proof target

Write $\rho(m)=r(m)/m$. Seek constants $C>0$ and $q>1$ such that, for all sufficiently large $m$,

$$
G(m)/m^2 \le C\rho(m)^q.
$$

Then $d(m)=-\log\rho(m)$ would satisfy $d(m^2)\ge qd(m)-\log C$. By Roth's theorem choose $m_0$ with $d(m_0)>\max(0,\log C/(q-1))$, within the range where the inequality holds. Iteration gives $d(m_0^{2^j})\gg q^j$. For intermediate $N$, partition the interval into pieces of length at most the preceding scale $M=m_0^{2^j}$. This gives $\rho(N)\le2\rho(M)$ for $M\le N<M^2$. Hence $r(N)\le N\exp(-c(\log N)^{\log_2 q})$ for all sufficiently large $N$. The target $q=\sqrt2$ would reach the square-root logarithm in the exponent. This is a conditional implication for three-term progressions. The grid inequality is unproved.

## What to count

Fix the contents of selected rows. For each remaining row, cross out every point that would form a triple with two fixed points. When the remaining row lies halfway between two fixed rows, columns $u,v$ on the outer rows forbid column $(u+v)/2$ whenever this is an integer. Also count triples in which the remaining row supplies an endpoint. Find the largest one-dimensional progression-free subset of the surviving columns. The sum of these capacities, plus the number of fixed points, bounds every completion of those fixed rows. This bound ignores triples involving multiple unfixed rows. With just one row left it is exact.

The [exhaustive search](../work/grid_row_exchange.py) gives grid maxima of 6, 9, 16, 17 and 21 for side lengths 3 through 7 respectively. On the 4-by-4 grid, the eight-point arrangement with row sets $\{0,1\},\{0,1,3\},\{3\},\{1,2\}$ cannot be improved by changing any two rows, or any two columns. Three rows suffice.

On the 6-by-6 grid, choosing three row indices in advance and taking the worst case over their contents gives an upper bound of 19, even for the best choice of indices. Choosing indices after seeing the arrangement gives the following counts. Each grid retains its given orientation and position.

| Points in the grid | Smallest completion bound from fixing three of its rows | Number of grids |
| ---: | ---: | ---: |
| 16 | 16 | 11,709 |
| 16 | 17 | 2,230 |
| 17 | 17 | 104 |

Python checks these finite statements. The table concerns grids already known to be progression-free of the indicated sizes. The independent exhaustive maximum search establishes the value 17.

A next experiment is to search for dense grids where **every** choice of a few rows leaves many high-capacity rows. Start with examples constructed to make many different pairs forbid the same columns. An obstruction to choosing row indices in advance is that all those rows could be empty. Each remaining row would then retain its full capacity in this bound. Choosing indices after seeing the configuration avoids that particular choice in a dense grid. The outstanding step is to bound capacities for arbitrary dense grids as the side length grows.
