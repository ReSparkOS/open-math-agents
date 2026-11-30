# Compressing many progression-free colourings into one field coordinate

**PROVED ON PAPER.** A subsequent construction shares one norm counter across inputs and gives an explicit separable graph on 39 inputs at the same 521-bit prime. Coloring all inputs together gives order \(\log p\) inputs for every sufficiently large prime. The separate-color construction below provides a simpler starting point and a comparison for the stronger results. [Explicit shared norm](Explicit-logarithmic-scalar-graph.md) · [Logarithmic dimension theorem](Logarithmic-dimension-full-graphs.md)

**PROVED ON PAPER.** For every sufficiently large prime \(p\) there is a scalar function \(f:\mathbb F_p^\ell\to\mathbb F_p\) whose full graph contains no nonconstant three-term arithmetic progression, with
\[
\ell\ \ge\ \bigl(1/(2\sqrt2)-o(1)\bigr)\sqrt{\log_2p}.
\]
The function can be represented by a separable polynomial of **total** degree at most \(p-1\). In particular, scalar graphs on three input variables exist for all sufficiently large primes. The estimate is a lower bound of constant times \(\sqrt{\log p}\). The optimal input dimension remains undetermined here.

**COMPUTED and PROVED ON PAPER.** The construction below also gives an evaluable scalar graph on **four** input variables at the explicit prime \(p=2^{521}-1\). The universal graph property follows from the digit proof. The small graph at \(p=73\) was exhaustively checked.

## The compression lemma

Suppose an odd prime field has a colouring \(c:\mathbb F_p\to[R]\) in which each colour class is progression-free. Let \(H\subset\{0,\ldots,T-1\}\) be an ordinary integer progression-free set of size at least \(R\), and inject the colours into \(H\) by \(h\). If \((2T)^\ell\le p\), set
\[
 f(x_0,\ldots,x_{\ell-1})=
 \sum_{j=0}^{\ell-1}(2T)^j h(c(x_j))\pmod p.
\]

Twice the largest possible integer tag is at most \(2(T-1)((2T)^\ell-1)/(2T-1)<p\). Consequently equality of the endpoint sum and twice the middle tag in the field implies ordinary equality. Both sides have carry-free radix-\(2T\) expansions. In each position the three labels are therefore an integer progression in \(H\); all three labels, and hence colours, agree. The three inputs in that coordinate also form a field progression in a single colour class, so they agree. This applies to every coordinate. Conversely, every point of the domain has exactly one assigned output by construction.

Univariate interpolation gives a polynomial \(g\in\mathbb F_p[X]\) of degree at most \(p-1\) representing the function \(h\circ c\). Then \(f=\sum_j(2T)^j g(X_j)\) has total degree at most \(p-1\) regardless of \(\ell\). No bound independent of \(p\) follows.

## Where the square root and its constant come from

Here is a deterministic colouring with no search. Write \(L=\log_2p\), choose an integer \(r=\sqrt{L/2}+O(1)\), and write representatives \(0\le x<p\) using \(d=\lceil L/r\rceil\) digits in radix \(2^r\). Set \(m=2^{r-1}\). Write each digit as \(m b_j+u_j\) where \(b_j\) is a bit and \(0\le u_j<m\). Use as colour the triple
\[
 \left(\lfloor 2x/p\rfloor,\ (b_j)_{j<d},\ \sum_{j<d}u_j^2\right).
\]

A monochromatic modular row lies entirely in one half of the interval of representatives. Thus its integer midpoint discrepancy has absolute value at most \(p-1\) and must vanish. The upper-digit bits agree, so their common contribution cancels. The lower digits add without carries. At each coordinate the residual digits form a progression, and equality of all squared norms forces the endpoint vectors to agree by the parallelogram identity. Hence the colouring is valid. Its colour count \(R\) obeys
\[
\log_2 R\le 1+d+\log_2(1+d(m-1)^2)
\le 2\sqrt{2L}+O(\log L).
\]

A Behrend palette for \(R\) labels exists in an interval of length \(T\le R\,2^{O(\sqrt{\log_2(2R)})}\). One elementary derivation uses \(n\) lower-half digit alphabets of size \(s\) in radix \(2s\). A common squared norm retains at least \(s^n/(1+n(s-1)^2)\) points in \([0,(2s)^n)\). For target bit length \(t\), take \(s=2^{\lfloor\sqrt t\rfloor-1}\), \(n=\lfloor t/\lfloor\sqrt t\rfloor\rfloor\). The log count is at least \(t-O(\sqrt t)\), so taking \(t=\log_2 R+O(\sqrt{\log_2(2R)})\) with a sufficiently large implicit constant suffices. This is the classical digit-sphere argument. [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331)

Thus \(\log_2(2T)\le 2\sqrt{2L}+O(L^{1/4}+\log L)\). Taking \(\ell=\lfloor L/\log_2(2T)\rfloor\) proves the stated result.

A stronger integer construction improves the constant directly. Suppose \(r_3(n)\ge n2^{-(c+o(1))\sqrt{\log_2 n}}\). A cap \(C\) inside \([0,\lfloor p/2\rfloor)\) is still a cap modulo \(p\). Take \(\lceil (p/|C|)(1+\ln p)\rceil\) independently uniform translates. The expected number of uncovered points is at most \(e^{-1}\), so some such family covers the field. Colour each point by its first covering translate. Its colour class is a subset of a translate of \(C\). Now \(\log_2 R\le(c+o(1))\sqrt L\), and the palette costs only \(o(\sqrt L)\) further bits. The same compression yields \(\ell\ge(c^{-1}-o(1))\sqrt L\). Improvements to integer lower-bound constants transfer in this direction. [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## An explicit scalar graph on four input variables

Take \(p=2^{521}-1\), \(r=16\), \(m=2^{15}\), and \(d=33\). For each field representative, concatenate the half-interval bit, its 33 upper-digit bits and the 36-bit squared-norm counter. The counter fits since
\[
33(2^{15}-1)^2=35,431,317,537<2^{36}.
\]
This makes one 70-bit colour. Concatenate the colours for four coordinates to form a 280-bit word. Interpret its bits as the **digits 0 and 1 in base three** and use the resulting integer as the output. This is a particular palette and packing with no translate search. Twice any output is at most \(3^{280}-1<p\), so the equality of tags has no modular wrap or ternary carry. Each ternary digit then agrees across all three points. The colour proof above completes the certificate.

The standard-library checker implements the full-domain function and tests the Lucas–Lehmer criterion for the specified prime. It checks all 73,842 nonzero-step rows in 27 smaller instances of the digit colouring. A separate first-fit partition of \(\mathbb F_{73}\) uses eight colours with largest ternary label 13; all 5,256 nonzero-step rows of its full one-variable graph pass. The 2,401 evaluations at the Mersenne prime check the tag range on selected inputs. The argument treating all \(p^4\) inputs is the proof above. [Executable certificate](../work/phase31_palette_graph.py) · [Run transcript](../work/phase31_palette_graph.log)

## What dimension would improve the integer bound?

**PROVED ON PAPER, conditional.** Suppose full scalar progression-free graphs exist on at least \((\lambda+o(1))\log_2 p\) inputs along a sequence of primes tending to infinity, where \(\lambda>0\) is fixed. Restrict to \(d\) inputs with \(d/\log_2 p\to\lambda\), fixing all other inputs. Regard the \(d+1\) field representatives of each graph point as integer digits in radix \(B=2p-1\). There are \(p^d\) integers in \([0,N_p)\), \(N_p=B^{d+1}\). Both endpoint sums and doubled center digits are at most \(2p-2<B\), so a nonconstant integer progression would give a nonconstant field progression in the graph. With \(L=\log_2p\), we get
\[
\log_2 N_p=(\lambda+o(1))L^2,\qquad
\log_2(N_p/p^d)=L+(d+1)\log_2(2-1/p)=(1+\lambda+o(1))L.
\]
The resulting integer lower-bound coefficient on this sequence is \((1+\lambda)/\sqrt{\lambda}\). In particular \(\lambda=1/4\) gives coefficient \(5/2\). This would improve the [double-checked integer coefficient](Ridge-fine-integer-lower-bound.md). Both have the same square-root exponent.

If such graphs exist for every sufficiently large prime, the bound holds for all sufficiently large integers \(N\). For each large integer \(j\), choose a prime in \([2^j,2^{j+1})\) by Bertrand's postulate. Then \(\log_2 N_j\sim\lambda j^2\); for any \(N\) use the first \(j\) beyond a fixed starting index with \(N_j\ge N\). As \(N\) grows, \(j\to\infty\) and \(N_{j-1}<N\le N_j\), so \(\log N_j/\log N\to1\) even without monotonicity. Partition \([0,N_j)\) into \(\lceil N_j/N\rceil\) intervals of length at most \(N\). Some interval has at least \(N p_j^{d_j}/(2N_j)\) graph integers; translate it into \([0,N)\). An arbitrarily sparse infinite prime sequence alone establishes only the subsequence assertion.

There is also an exact interval averaging argument. The largest encoded integer is \((N_p-1)/2\). The encoded set therefore stays progression-free modulo \(N_p\), since the absolute value of any midpoint discrepancy is at most \(N_p-1\). For \(N\le N_p\), randomly translate this cyclic set and intersect with the interval \([0,N)\). Some translate has at least \(Np^d/N_p\) points there, and its intersection is progression-free as integers.

**IDEA.** The constructive result in this note guarantees order \(\sqrt{\log p}\) inputs. Taking \(d\) on this scale in the displayed radix construction gives \(\log N_p\) of order \((\log p)^{3/2}\) and a log-density loss of order \((\log N_p)^{2/3}\). A quarter of \(\log_2p\) inputs on sufficiently frequent primes would give the integer improvement above. Bridging those dimension scales is an open step in this approach.

## Relation to the circle selector

The earlier dyadic selector also covers a group by translates of a cap and chooses one lift per base point. There its tag separates midpoint rows in circle cells, and the conclusion concerns progression mass. Here an AP-free integer palette and carry-free packing share one field coordinate among many independent inputs. Every physical midpoint row in the finite graph is trivial. This produces a finite-field graph existence result and an escape from low-degree hash obstructions. It gives no new integer bound for Erdős #142. [Complete dyadic selectors](Complete-dyadic-selectors-and-progression-mass.md) · [Binary quartic obstruction](QuarticGraphNormalForm.lean)
