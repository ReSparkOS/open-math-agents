# Eighteen points at ternary cut width two

Split a four-digit ternary word into its first $k$ digits and its remaining $4-k$ digits, with leading zeros allowed. Put a nonzero matrix entry exactly where the corresponding integer belongs to $A$. At each of the three cuts ask that *some* such rational matrix have rank at most two.

**COMPUTED.** The largest progression-free subset of $[0,81)$ meeting these conditions has **18** elements. One maximizer is

$$
\{0,3,7,8,18,21,25,26,37,38,54,57,61,62,72,75,79,80\}.
$$

Its ternary description takes first two digits in $\{0,2\}^2$ and last two digits in $\{00,10,21,22\}$, then adds $1101$ and $1102$. At each cut the actual zero-one matrix has two distinct nonzero rows with disjoint supports. Consequently the same indicator gives rank exactly two over every field simultaneously at all cuts. The fixed-witness checker enumerates progressions and verifies the three integer rank factorizations. [Witness checker](../work/phase11_width_witness.py)

**PROVED ON PAPER.** In every dimension $d\ge4$ this gives an integer progression-free set of size $18\cdot 2^{d-4}$. Append $d-4$ higher ternary digits from $\{0,2\}$. The high block $H$ is itself progression-free, since its lowest digit must be constant in an arithmetic progression modulo $3$, and one can then divide by $3$. Every $H$ is even. An integer progression in the combined words has $81(H_1+H_3-2H_2)=-(a_1+a_3-2a_2)$. The right side has absolute value at most $160$, whereas a nonzero left side has absolute value at least $162$. Thus both blocks are constant on the three words. Within the high block each cut has indicator rank one. Within the four-digit block the nonzero rows of its matrix are merely repeated.

**COMPUTED.** In fact every width-two progression-free four-digit block with at least 17 points has triples realizing each of the four signed defects $x+z-2y\in\{-81,81,-1,1\}$. The searches exclude blocks omitting $-81$ and blocks omitting $-1$; reflection $x\mapsto80-x$ gives the other two signs and preserves all cut ranks. Hence two consecutive four-digit blocks of this size, even with different choices of sets, always produce an integer progression when their words are independently concatenated. Choose defect $81$ below and $-1$ above. The upper triple necessarily has distinct entries in at least two slots and the combined triple is nonconstant. For the displayed maximizer the square contains $(0,323,646)$. These finite certificates distinguish the fixed $9/8$ gain from unrestricted repetition.

## Exact maximum for arbitrarily many independent blocks

**PROVED ON PAPER using four COMPUTED certificates.** For every $t\ge1$, the largest progression-free set obtained by independently concatenating $t$ four-digit blocks of cut width at most two is exactly

$$18\cdot16^{t-1}.$$

The block sets can differ at every position. Independence ensures that the cut ranks of the combined set are also at most two. At a cut inside one block, earlier admissible prefixes and later admissible suffixes merely repeat the rows and columns of a rank-two realization, with zero rows and columns for inadmissible prefixes and suffixes.

To prove the upper bound, assume the blocks are nonempty. Every prefix product must be progression-free, since any progression there could be completed with three identical suffixes. For a prefix of $j$ blocks, let $S_j\subseteq\{-1,+1\}$ consist of its attainable *nonzero* defects divided by $81^j$, keeping only integer quotients. The range of all prefix defects is strictly between $-2\cdot81^j$ and $2\cdot81^j$. Also, zero is always attainable by a constant triple. Thus $S_0$ is empty. On adjoining a block with defect $e$, an incoming carry $c\in S_j\cup\{0\}$ gives outgoing carry $c'$ precisely when $e+c=81c'$. Any representation of $c\ne0$ already has a nonconstant prefix. For progression-free products, that carry cannot make a transition to zero.

A block with at least 17 points must start with $S_j$ empty because it realizes both $1$ and $-1$. It ends with $S_{j+1}=\{-1,1\}$ since it also realizes both $81$ and $-81$. Between two such blocks there must therefore be a block that takes a nonempty carry set to the empty set. If its incoming set contains $+1$, the block must omit the five defects $-81,81,-1,80,-82$. The first two would make a new nonzero carry from zero. The third would complete a nonconstant progression. The last two would take the incoming $+1$ to $+1$ or $-1$. If the incoming set contains only $-1$, reflect the block. The fourth checked CNF below proves that any block omitting these five defects has at most 14 points.

Pair each block of size above 16, except the last one, with such a block after it and before the next large block. These pairs are disjoint, and each contributes at most $18\cdot14=252<16^2$. Every other block except possibly the last large one contributes at most 16. This proves the upper bound. The construction above, with a single 18-point block followed by $t-1$ blocks of four Cantor digits, attains equality.

**LEAN-CHECKED.** Assign weight 16 to the empty carry set and 18 to each nonempty set. Lean proves that a block of size $m$ taking $S$ to $T$ satisfies $m\,w(S)\le16w(T)$ and multiplies this inequality over a sequence of any length. The Lean statement takes the four finite capacity results and the displayed carry transition rules as explicit hypotheses. The connection to independently encoded integers is given by the prefix-defect calculation above. [Lean certificate](FourDigitCarryPotential.lean) · [Build log](../work/phase11_width_potential_lean.log)

## Exact upper certificates

At a three-row cut, minimum rational rank at most two is equivalent to the existence of a nonempty dependence support among the three rows that intersects no occupied column in precisely one cell. Necessity follows by restricting a nonzero row relation to each column. For sufficiency take the dependence coefficients to be one on that support. On its intersection with any column, put nonzero integers summing to zero whenever the intersection has size at least two. The remaining occupied entries are unrestricted.

At the middle cut, remove the inactive rows and columns. In a rank-two rational factorization, each nonzero row vector of the left factor has a one-dimensional annihilator and each nonzero column vector of the right factor spans a line. Their product is zero precisely when those lines coincide. Consequently any two active rows have identical or disjoint sets of zero positions among the active columns. Conversely, given that condition, give each nonempty zero group a distinct integer label. Unmatched rows and unmatched columns receive separate, fresh labels. The matrix entry $u_r-v_c$ realizes the desired support, has rank at most two, and can be completed by zero rows and columns. Equivalently, no active two-by-two rectangle has exactly one occupied cell.

The four CNFs encode this characterization, all ordinary integer progression prohibitions, and a cardinality threshold. Three also prohibit specified signed defects. CaDiCaL produced the four DRAT certificates and the separate DRAT-trim program verified each certificate. The verifier confirms unsatisfiability of the supplied CNF. The preceding equivalences justify translating the result to rational cut rank. [CNF generator](../work/phase11_width_sat.py) · [DRAT-trim](https://github.com/marijnheule/drat-trim)

| Obstruction | Variables | Clauses | CNF | Compressed proof |
|---|---:|---:|---|---|
| 19 ordinary points | 633 | 11,375 | [Input](../work/phase11_width_19.cnf) | [Proof](../work/phase11_width_19.drat.gz) |
| 17 points omitting defect $-1$ | 633 | 13,015 | [Input](../work/phase11_width_neg1.cnf) | [Proof](../work/phase11_width_neg1.drat.gz) |
| 17 points omitting defect $-81$ | 633 | 12,195 | [Input](../work/phase11_width_neg81.cnf) | [Proof](../work/phase11_width_neg81.drat.gz) |
| 15 points in a block taking $+1$ to the empty carry set | 633 | 16,336 | [Input](../work/phase11_width_reset.cnf) | [Proof](../work/phase11_width_reset.drat.gz) |

Run the following from the repository root with DRAT-trim on the executable path. The checked version was commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985. Verification from the stored files needs no SAT solver.

~~~sh
python work/phase11_width_witness.py
for id in 19 neg1 neg81 reset; do
    gzip -cd "work/phase11_width_$id.drat.gz" | drat-trim "work/phase11_width_$id.cnf"
done
~~~
