# A slice-rank barrier for integer digit products

**PROVED ON PAPER.** Let $D$ be a finite set of integers and $K$ any field. Suppose a tensor $W:D^3\to K$ is nonzero at every $(d,d,d)$ and vanishes off $x+z=2y$. Its slice rank is exactly $|D|$. The coefficients on actual progressions are arbitrary. In particular, the statement applies directly to the ordinary integer equation, including carries in any digit encoding.

**Proof.** Order the first and third coordinates by the usual order and the second coordinate by its reverse. If two support entries are comparable, the two endpoint coordinates increase and the middle coordinate decreases. Since the sum of the endpoints equals twice the middle for both entries, all three coordinates stay equal. Thus the support is an antichain. Proposition 4 of Sawin and Tao identifies slice rank on an antichain with the least size of a cover by coordinate slices. Each coordinate slice covers at most one of the mandatory diagonal entries. Taking all slices in the first coordinate gives the reverse inequality. This ordered-equation result is a direct application of the published theorem. [Sawin and Tao, Proposition 4](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/)

## Allowing the midpoint slot to vary

**PROVED ON PAPER.** Fix positive integer radices $b_0,\ldots,b_{r-1}$ and nonempty digit sets $D_i\subseteq\{0,\ldots,b_i-1\}$. Encode a word as the ordinary integer $\sum_i x_i\prod_{h<i}b_h$. For three words $x,y,z$, consider a single product

$$
W(x,y,z)=\prod_{i=0}^{r-1}W_i(x_i,y_i,z_i).
$$

Assume that the restriction to $A^3$ is diagonal, with nonzero diagonal, for every three-term-progression-free subset $A$ of the encoded box. A digit is *active* if some local off-diagonal coefficient is nonzero. If at least two digits are active, then one slot is the midpoint of **every** local off-diagonal support entry. In particular, $W$ has slice rank exactly $\prod_i |D_i|$.

**Proof.** Applying the hypothesis to singleton sets shows that every local diagonal coefficient is nonzero. Using a single off-diagonal row in one digit and diagonal entries everywhere else produces three integers in the support. Their set must contain a nontrivial progression, so their digits are three distinct entries of an ordinary progression. There is a unique middle slot.

Choose rows from two different active digits and keep all other digits common. The higher varying digit fixes the order of the three integers and hence their only possible middle slot. In the midpoint equation with that slot, the contribution of the higher digit vanishes. Every common digit also contributes zero. The lower digit must therefore satisfy the very same midpoint equation. Since the choice of either local row was arbitrary, all rows in the two active digits have the same middle slot. Applying this to all pairs gives the assertion. The full product support now satisfies one ordered integer equation, up to permutation of the three slots. The preceding antichain argument applies.

**LEAN-CHECKED.** The exact two-block identity allows any high digits $x<y<z$ with $x+z=2y$ and any low blocks $a,b,c\in[0,B)$. The words $Bx+a, By+b, Bz+c$ form a progression in some order precisely when $a+c=2b$. In radix three, the two locally valid rows $(0,1,2)$ and $(0,2,1)$ yield the progression-free witness $(0,5,7)$. The Lean file verifies this identity and the support antichain property. The slice-rank conclusion uses the published linear-algebra theorem. [Lean certificate](DigitWitnessOrientation.lean)

The proof requires a single product with independently selectable local support entries. A sum of digit products can cancel mixed-middle entries, and the one-active-digit case can already represent an arbitrary unordered witness on that digit. Bounds using either mechanism require a separate argument.
