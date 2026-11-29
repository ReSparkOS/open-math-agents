# One polynomial cannot beat the half-cube

**PROVED ON PAPER.** Let $S\subset[0,1)^d$ be measurable. Suppose one real polynomial $P$ in the ordinary representatives satisfies the EHPS midpoint inequality on $S$. Then $|S|\le 2^{-d}$, regardless of its degree or the shape of $S$. The open half-cube and $P(x)=2\lVert x\rVert^2$ attain equality. The same upper bound holds if one only requires strictly positive height gain at distinct endpoints. This is a restriction on the height. The earlier convex-set bound allowed every height but restricted the shape. [Convex shape theorem](Convex-torus-barrier.md) · [EHPS, Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2)

## Half-period overlaps force a polynomial identity

**PROVED ON PAPER.** Write each point uniquely as $u+i/2$ with $u\in[0,1/2)^d$ and $i\in\{0,1\}^d$. Volume greater than $2^{-d}$ forces two distinct lifts $i,j$ to occur together on a set of base points of positive measure. Put $v=(j-i)/2$. Since $2v$ is integral, the rows with coincident endpoints interchange $x$ and $x+v$ as middle and endpoint. They force $P(x)=P(x+v)$ on the overlap.

For the strict-only variant the same identity holds almost everywhere on that overlap. Pick a density point $x$ of $S\cap(S-v)$ away from the walls of the cube. There are nonzero $t$ arbitrarily close to zero with $x-t,x+t\in S$, by reflecting a ball centered at $x$ and using density one. Their modular midpoint can be $x+v$, so continuity gives $P(x)\ge P(x+v)$. Apply the same argument at $x+v$, which is a density point of $S$, for the reverse inequality.

A nonzero real polynomial has a zero set of Lebesgue measure zero, by induction in the number of variables using the one-dimensional root bound and Fubini. Thus $P(X+v)-P(X)$ is identically zero. For every real $z$, the univariate polynomial $P(z+tv)$ is periodic in $t$, hence constant. A positive-measure interior restriction $E$ of $S$ contains an ordinary triple $y-tv,y,y+tv$ for sufficiently small $t>0$, since $|E\cap(E-tv)\cap(E+tv)|\to|E|$. This triple has height gain zero and distinct endpoints, a contradiction. On the open half-cube the midpoint equation is ordinary in every coordinate, so the stated sharpness example has gain exactly $\lVert x-z\rVert^2$.

**PROVED ON PAPER (piecewise extension).** Suppose $h=P_i$ on each of finitely many measurable pieces $S_i$. If $S_i\cap(S_j-v)$ has positive measure for an ordinary nonzero displacement $v$ with $2v$ integral, then $P_i(X)=P_j(X+v)$ as polynomials. The same density argument uses the individual pieces even for strict-only heights. A polynomial on a positive-volume occupied piece can have no nonzero real translation period, by the ordinary-triple argument above. Consequently two such pieces can match at only one displacement; the sum of the oriented displacements on any cycle of matching pieces must vanish. These are exact algebraic restrictions on any search for positive-volume doubled regions.

## A discontinuity for the published height

**PROVED ON PAPER.** Fix $\varepsilon=1/60$, $A=24/\varepsilon^2$, and write $s=a+b$. Extend the published height to the whole unit square by its formula. Add a constant $\lambda$ only on the branch $a\ge1/2$.

$$P_L=A s^2+6a^2,\qquad P_{R,\lambda}=A s^2+6(a-1/2)^2+\lambda.$$

If $\lambda=0$, the published tile of area $4063/14400$ works. Across the two branches, translating by $v=(1/2,-1/2)$ gives the exact identity $P_{R,0}(x+v)=P_L(x)$. If $\lambda\ne0$, neither branch can pair with itself at any nonzero shift because its quadratic matrix is positive definite. Comparing linear terms across branches forces $v$ to equal the same $(1/2,-1/2)$, up to reversing the orientation. The constants then require $\lambda=0$. The piecewise theorem now gives the upper bound $1/4$ for every nonzero perturbation. The open half-square in the left branch attains $1/4$: with endpoint difference $(a,b)$ the residual is $\tfrac12[A(a+b)^2+6a^2]-a^2-b^2\ge0$, since at $A=4$ twice this residual is $2(2a+b)^2$ and $A\ge4$.

Thus a change of arbitrarily small uniform magnitude $|\lambda|$ lowers the optimal admissible area by **at least $463/14400$** in this family. An overall additive constant can always make the height nonnegative. This shows why numerical fitting needs to preserve the exact identities between branches. [Exact area and continuum-height verification](Continuum-quadratic-certificate.md)

## A degree bound even when the polynomial changes with the grid

**PROVED ON PAPER.** Let $q=2m$ and take the integer grid $\{0,\ldots,q-1\}^d$, with midpoint rows taken modulo $q$. Suppose its height is a real polynomial of degree $k$ evaluated at grid representatives, satisfying weak gain on repeated endpoints and strict gain on distinct endpoints. For $k\ge1$, at least one of the following two bounds applies:

$$\frac{|S|}{q^d}\le 2^{-d}+\frac{\binom{2^d}{2}(k-1)}{2^{d-1}q},\qquad
\frac{|S|}{q^d}\le d\,\frac{r_3(q)}q.$$

To prove the first bound, take the base grid $\{0,\ldots,m-1\}^d$. A pair of co-occupied lifts $i,j$ lies in the zero set of $P(u+mi)-P(u+mj)$, of degree at most $k-1$. If this difference is nonzero it has at most $(k-1)m^{d-1}$ zeros on the product grid. Indeed, for a nonzero polynomial of degree $r$ and leading degree $l$ in the last variable, its leading coefficient has at most $(r-l)m^{d-2}$ zeros on the other coordinates by induction. All other fibers contribute at most $l$ zeros each. Over a base point with $n$ occupied lifts its excess above one is at most $\binom n2$. Summing over the lift pairs proves the bound.

If any difference is identically zero, $P$ is constant along all lines in the primitive direction $j-i$. Each line has at most $q$ integer sites and contains at most $r_3(q)$ selected sites, since an ordinary three-term progression would have height gain zero. Each line starts on at least one of $d$ boundary faces, giving at most $d q^{d-1}$ lines. This also handles constant polynomials. By Roth's theorem $r_3(q)=o(q)$. Thus on even grids a different polynomial of degree $o(q)$ at every size still gives limiting upper density $2^{-d}$. In the plane, a sequence with density at least $7/24$ for all sufficiently large even sides must have $k\ge 1+q/72$. The even-modulus hypothesis supplies exact half-period pairs. [Roth density theorem and quantitative bounds](https://arxiv.org/html/2406.12290v1#S1)

**COMPUTED.** The ancillary checker enumerates the possible lift identities for both branch perturbations, verifies the residual factorization and the finite density coefficient, and checks the sharpness example on representative grids. The arguments above cover every real coefficient and degree. [Exact arithmetic checks](../work/phase8_polynomial_height.py)
