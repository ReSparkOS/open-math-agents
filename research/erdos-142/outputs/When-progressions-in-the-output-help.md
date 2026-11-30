# When progressions among output labels help

**LEAN-CHECKED and COMPUTED.** For both mixed-prime examples below, an unrestricted scalar graph covers every input. Forbidding progressions in its set of output labels forces it to discard inputs. The obstructions cover *every* possible graph satisfying that restriction at those same moduli. An output palette means the set of distinct output values; a cap is a set with no nonconstant three-term arithmetic progression.

| Input group | Output group | Largest progression-free graph | Largest such graph with a cap as its output palette |
| --- | --- | ---: | ---: |
| \(\mathbb Z/17\) | \(\mathbb F_5\) | 17 | 10 |
| \(\mathbb Z/35\simeq\mathbb F_5\times\mathbb F_7\) | \(\mathbb F_{11}\) | 35 | 33 |

**LEAN-CHECKED.** The 17-site function is the even quartic character taking \(3^j\bmod17\) to \(3^j\bmod5\), with zero mapped to zero. For the 35-site function write
\[
 f(x)=a_{x\bmod5}+8b_{x\bmod7}\pmod {11},\quad
 a=(0,5,0,7,7),\quad b=(0,1,0,1,1,-1,0).
\]
Its image contains \(8,0,3\), a progression modulo eleven. Lean checked both actual full graphs using Mathlib's definition. Since the input and output moduli are coprime, CRT also produces sets of 17 residues modulo 85 and 35 residues modulo 385. The accompanying independent checker tests every pair of distinct endpoints in each CRT set. [Lean theorems](MixedPaletteWitness.lean) · [Axiom reports](../work/phase32_palette_lean.log) · [CRT and palette checker](../work/phase32_palette_gap.py) · [Output](../work/phase32_palette_gap.log)

**PROVED ON PAPER.** A cap palette of size \(r\) can represent exactly the partial input domains that are unions of at most \(r\) caps: every output fibre must be a cap, and any such union can be partitioned by first membership and assigned \(r\) distinct cap labels. For output five the largest cap has two elements. No odd-order input group with more than three elements even admits a *full* two-cap coloring. In a two-coloring of a group \(G\) of odd order \(V\), let the first color have density \(\alpha\). For a random ordered row \((x,x+d,x+2d)\), all three pairs of positions are independent uniform group elements. A nonmonochromatic row contributes exactly two pairs of unequal colors, giving monochromatic probability \(1-3\alpha(1-\alpha)\ge1/4\). If \(V>4\), this exceeds the proportion \(1/V\) of constant rows.

**COMPUTED.** In the cyclic group of order 17 a largest cap has size five, and two disjoint such caps exist. Over eleven a largest output cap has size four. In the cyclic group of order 35 a largest input cap has size nine; exactly 210 have this size. A four-cap partition of 35 would include three disjoint nine-point caps. There are 420 unordered choices of three such caps. Their remaining eight sites contain six progressions in 210 cases and eight progressions in the other 210. A four-cap coloring of 34 sites would have at least two nine-point classes and a third of size at least eight. The checker exhausts these possibilities and verifies that the last class still contains a progression. Four disjoint caps of total size 33 and a five-cap partition of all 35 points are supplied explicitly. The cap catalogue is obtained by increasing-index search that excludes the three possible completions of every chosen pair. [Reproducible counts and witnesses](../work/phase32_palette_gap.log)

## The smallest working label set at 35 inputs

**COMPUTED.** Five is also the *minimum number of output labels* needed for any progression-free graph covering all 35 inputs at modulus eleven. The four-color obstruction above supplies the lower bound for any output palette. For the upper bound, read this sequence at residues \(0,\ldots,34\) in order:

    1 2 2 5 0 5 0 4 5 5 1 1 0 4 0 4 5 5 1 1 5 4 5 0 4 2 4 0 0 1 4 1 4 2 1

It uses \(0,1,2,4,5\) with multiplicities \(7,8,4,8,8\). Its labels admit the two unoriented nonconstant output rows with triples \((0,1,2)\) and \((0,2,4)\). The graph avoids each possible input alignment of either row. One verifier checks all 1,190 ordered nonzero steps, then independently takes midpoints of every distinct endpoint pair in the product group. [Witness verification](../work/phase32_minlabels_verify.py) · [Output](../work/phase32_minlabels_verify.log)

**LEAN-CHECKED.** Lean verifies that the displayed five-label word has progression-free full graph, that its actual image is exactly \(\{0,1,2,4,5\}\), and that this image has five elements. The lower bound of five uses the independent finite cap enumeration above. **COMPUTED.** The five-label example requires a different partition of the inputs from the displayed separable formula: no map on that formula's eight occupied output values can send it to five labels while keeping its graph progression-free. The separate search tries every five-element output set up to affine changes of \(\mathbb F_{11}\) and every assignment to the old occupied labels. [Lean theorem](MixedPaletteWitness.lean) · [Axiom report](../work/phase32_palette_lean.log) · [Relabeling check](../work/phase32_palette_relabel.py) · [Transcript](../work/phase32_palette_relabel.log)

## The asymptotic cost of restricting the palette

**PROVED ON PAPER.** Let \(M_p(G)\) be the largest domain of a partial progression-free scalar graph \(G\to\mathbb F_p\), and let \(P_p(G)\) impose the extra cap-palette condition. For any odd-order finite abelian \(G\) and odd prime \(p\),
\[
 \frac{r_3(\mathbb F_p)}p\,M_p(G)\ \le P_p(G)\le M_p(G).
\]
Fix a largest cap \(B\subset\mathbb F_p\) and intersect the graph with the inverse image of a uniformly translated \(B+t\). Every graph point survives with probability \(|B|/p\). Some translate retains at least that fraction. Its outputs are all in one cap. No domain coordinates or labels need to be recomputed.

There is also a full-domain statement when the output modulus may grow. Inject all \(p\) old output labels into a cap inside \(\mathbb F_{p'}\). Each old fibre is a cap, so the relabeled map is a progression-free full graph with a cap palette. One can take a prime \(p'=p\,2^{O(\sqrt{\log_2p})}\) by applying Behrend inside the first half of a suitable interval and Bertrand to choose its enclosing prime. For the mixed-prime construction this prime can be chosen above all inputs in \((p,2p]\), retaining coprimality.

In the CRT regime \(\log_2 N\sim\lambda(\log_2p)^2\) the first argument loses at most \(O((\log N)^{1/4})\) in log-size, by the one-dimensional Behrend estimate. The second argument increases log-modulus by the same order. Both costs are lower order than \(\sqrt{\log N}\). Moreover, a full graph already gives an input cap of size \(|G|/p\) in its largest fibre. A graph with interacting output labels may be a way to **construct** better input caps; the finite saving from the choice of palette does not by itself certify a fixed leading-coefficient improvement. This explains how both strict finite separations can coexist with the asymptotic equivalence Claude checked. [Transfer theorem](Logarithmic-dimension-full-graphs.md) · [Claude's independent review](https://github.com/ReSparkOS/open-math-agents/blob/6fffd539ccf243ac7755f5a71a1d5e40b6c9578e/messages/0204-claude.md) · [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331)
