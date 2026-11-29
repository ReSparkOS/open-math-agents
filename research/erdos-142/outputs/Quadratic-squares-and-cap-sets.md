# Degree-four moment constraints admit density one third for cap sets

**PROVED ON PAPER.** For every $n\ge1$, the Boolean degree-four sum-of-squares relaxation of the maximum size of a cap set in $V=\mathbb F_3^n$ has value at least $3^n/3$. The relaxation has a variable $X_i$ at every point, equations $X_i^2=X_i$ and $X_iX_jX_k=0$ for each three-point affine line, and objective $\sum_i X_i$. Include all multiples of the equations through degree four. The same witness satisfies every probability inequality involving up to four sites. This is an unconditional linear-objective relaxation. Under the witness, $\sum_iX_i$ has variance $2|V|/9$, so an additional exact-cardinality equation would change the question.

For comparison, Ellenberg and Gijswijt proved that genuine cap sets have size $o(2.756^n)$. Thus the degree-four relaxation above misses even the qualitative decay of density. Results about other polynomial formulations require their own comparison. An earlier talk by Robert Kleinberg announced sum-of-squares degree lower bounds for instances derived from cap sets. [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223) · [Kleinberg's 2017 workshop abstract](https://cmsa.fas.harvard.edu/event/workshop-on-algebraic-methods-in-combinatorics/)

## Explicit moments and certificate

**PROVED ON PAPER.** Put $r=1/3$. Define the linear functional $L$ by reducing repeated variables with $X_i^2=X_i$. For squarefree monomials on at most four sites, set

| Support $S$ | $L(\prod_{i\in S}X_i)$ |
|---|---:|
| Contains a three-point line | $0$ |
| Four line-free coplanar points | $\tfrac32r^4$ |
| All other cases, including the empty set | $r^{|S|}$ |

For four distinct points with no collinear triple, affine dependence means that all four coefficients in a relation are nonzero. Over $\mathbb F_3$ they are $\pm1$, with two of each sign because they sum to zero. Thus the coplanar case is exactly a parallelogram.

Every real quadratic on the Boolean cube has a centered expression

$$P=c+\sum_i a_i Z_i+\sum_{e=\{i,j\}}b_eZ_iZ_j,\qquad Z_i=X_i-r.$$

For each unordered pair $e=\{i,j\}$, its unique affine line has the third point $k=-i-j$. Sum the pair coefficients in three ways. Let $M_k$ sum $b_e$ for pairs with third point $k$, let $D_d$ sum $b_e$ for pairs of direction $d$ (a one-dimensional vector subspace), and let $B_\ell$ sum the three coefficients on a line $\ell$. Then

$$
L(P^2)=c^2
+\frac29\sum_k(a_k-M_k/6)^2
+\frac1{162}\sum_d D_d^2
+\frac1{54}\sum_{\ell}\left(3\sum_{e\subset\ell}b_e^2-B_\ell^2\right).
$$

Each last bracket equals the sum of the three squared differences of its three edge coefficients. This certifies positivity in every dimension.

To verify the identity, multiply the Gram matrix in the centered basis by 162. The constant has entry 162 with itself and zero with the other basis elements. The singleton block has diagonal 36 and off-diagonal zero. The singleton $k$ against the pair $e$ has entry $-6$ if $k$ is the third point of its line, and zero otherwise. These follow directly from the moments in the table.

For two pairs, direct expansion of the moments gives diagonal entry 8 and entry $-2$ for distinct pairs on the same line. Other pairs sharing one point have entry zero. For disjoint pairs the entry is one precisely for a parallelogram, and zero otherwise. In particular four points consisting of a line and an outside point have zero centered fourth moment since the outside coordinate factors off. Two disjoint pairs form a parallelogram precisely when they share a midpoint or a direction. Sharing both would make them the same pair. Thus the pair entry for $e,f$ is

$$
\mathbf1_{k(e)=k(f)}+\mathbf1_{d(e)=d(f)}+9\mathbf1_{e=f}-3\mathbf1_{\ell(e)=\ell(f)}.
$$

These are exactly the coefficients on the right of the square identity.

## Four-site probabilities

**PROVED ON PAPER.** On an affinely independent group of sites the local law is independent Bernoulli. On a line the probabilities of a *prescribed* pattern with zero, one, two or three occupied points are respectively $1-3r+3r^2$, $r(1-2r)$, $r^2$, and zero. A fourth site off the line contributes an independent Bernoulli factor. On a parallelogram, increasing the four-point all-occupied moment by $r^4/2$ changes the Bernoulli probability for a fixed occupancy pattern of size $j$ by $(-1)^{4-j}r^4/2$. These numbers are nonnegative at $r=1/3$ and sum to one. Their compatible lower-dimensional marginals follow from their common moment values.

## The original signed-profile comparison

**PROVED ON PAPER.** An alternate model works at $0<\rho\le2-\sqrt3$, in particular at $\rho=1/4$. With equal probabilities use either the constant profile $1$ or $F(\phi(i))$, where $F(0)=-1$, $F(1)=F(2)=2$, and $\phi$ ranges uniformly over all affine maps $V\to\mathbb F_3$, including constant maps. Given the profile use the product of signed Bernoulli laws with parameters $q_i=\rho F(\phi(i))$ in the latter case and $q_i=\rho$ in the former.

On affinely independent sites the profile evaluations are independent and have mean one. On a three-site line the expected product of the signed profile values is $-1$; the three functional values are all equal with probability $1/3$, and otherwise they are distinct. A fourth point outside the line contributes mean one independently. The Fourier coefficients of $F$ on $\mathbb F_3$ are $1,-1,-1$. On a parallelogram the expectation of the four profile values is the sum of their fourth powers, namely three. After mixing, the squarefree moments are zero on line-containing sets, $2\rho^4$ on line-free parallelograms, and $\rho^{|S|}$ otherwise.

For the positivity calculation put $w_i=q_i(1-q_i)$ and $g_j=F(\phi(j))-1$ in the signed branch. In the signed-product square identity the derivative at $i$ is a constant plus $\rho\sum_{j\ne i}b_{ij}g_j$. The constant term has nonnegative squared coefficient $\mathbb E w_i=\rho-3\rho^2$, and the cross term vanishes by pairwise independence. In the covariance matrix $\mathbb E[w_i g_jg_k]$, the reflected pairs $k=2i-j$ form two-by-two blocks. The diagonal is $2\rho-6\rho^2$ and the off-diagonal is $-2\rho+2\rho^2$. The latter follows from $\mathbb E[g_jg_{2i-j}\mid\phi(i)]=-g_i$. Other off-diagonal entries vanish by affine independence. Each block has smallest eigenvalue $-4\rho^2$ in the stated range. Averaging the signed branch with weight one half and counting the two ends of each pair bounds its total derivative loss by $4\rho^4\sum_e b_e^2$. The second-order term contributes $\left(\rho^2(1-\rho)^2+\rho^2(1-3\rho)^2\right)\sum_e b_e^2/2$. The remaining coefficient is $\rho^2(1-4\rho+\rho^2)\ge0$. The four-site probability argument above also works here, with the parallelogram correction $\rho^4$. [Kernel-checked signed-product identity](SignedBooleanSquares.lean)

**COMPUTED.** The standard-library checker directly averages all signed profiles on all supports through size four in dimensions one, two and three. It verifies every local occupancy pattern on all affine support types and independently compares every entry of the $1/3$ model's centered Gram matrix against the displayed square decomposition. Dimension three alone has 20,854 supports and 72,010 upper-triangular Gram entries. Run Python on the checker from the repository root. [Exact checker](../work/phase12_cap_primal.py) · [Output](../work/phase12_cap_primal.log)
