# A signed overlap profile for progression-free integer sets

**PROVED ON PAPER.** Let \(A\subseteq\{0,\ldots,N-1\}\) be a nonempty set without a nonconstant three-term progression. Write \(n=|A|\), \(C(v)=|\{x\in A:x+v\in A\}|\). For distinct positive steps \(d_1,\ldots,d_s\), put
\[
D=\sum_i(1-2C(d_i)/n),\qquad q(u)=\sum_i u_i d_i.
\]
Fix any subset \(J\) of the indices. Draw independent uniform signs \(Z_i\in\{-1,1\}\) on \(J\), and set the other coordinates to zero. Then
\[
\mathbb E_Z\left|\frac{C(q(Z))}{n}-2^{-|J|}\right|
\le 3\varepsilon\le \tfrac32(2s-1)D. \tag{1}
\]
Here \(\varepsilon\) is an observable error, defined below. One can apply the same theorem using only the steps in \(J\), often obtaining a better error. The estimate allows coincidences among sums of the steps. In particular, perfect pairing at every step determines the overlap at **every** signed partial sum.

**PROVED ON PAPER.** Let \(\mu\) be the probability law of the sum of a uniform binary word in the steps, with all address multiplicities included. With counting convolution and counting \(L^2\),
\[
\left|\frac{\|1_A*\mu\|_2^2}{n}-(3/4)^s\right|\le3\varepsilon,
\qquad
\frac{n}{N+\sum_i d_i}\le\frac{n}{|A+\operatorname{supp}\mu|}
\le (3/4)^s+3\varepsilon. \tag{2}
\]
This gives global expansion with an error polynomial in the number of steps and their pairing defects. The exact packing theorem has a stronger exponential base at zero defect. A proof for arbitrary sets of extremal size would have to produce appropriate steps or an alternative increment. [Canonical fibres and exact packing](Global-packing-of-saturated-shifts.md)

## A four-value decoder

**PROVED ON PAPER.** Label \(x\in A\) by the binary address \(b_i(x)=1_{x-d_i\in A}\) and centre \(t=x-q(b(x))\). For a centre \(t\), let \(F_t\) be its set of occupied addresses. The map \(u\mapsto t+q(u)\) is injective on \(F_t\) because a site has a unique label. Sampling \(t\) with probability \(|F_t|/n\) and then a uniform address in \(F_t\) gives a uniform site of \(A\). Replace that address by a uniform binary word \(U\). The variation distance between these two experiments, including the centre, is
\[
\varepsilon=\frac1n\sum_t |F_t|(1-|F_t|/2^s).
\]
The Boolean boundary estimate in the linked canonical-fibre proof gives \(2\varepsilon\le(2s-1)D\). The steps need no additive independence.

At fixed \(J\), \(U+Z\) has coordinates in \(\{-1,0,1,2\}\). Decode each coordinate into two bits \(l,m\) as follows.

| \(U_i+Z_i\) | \(-1\) | \(0\) | \(1\) | \(2\) |
|---|---:|---:|---:|---:|
| \(l_i\) | 1 | 0 | 1 | 0 |
| \(m_i\) | 0 | 0 | 1 | 1 |

Coordinatewise \(U_i+Z_i=2m_i-l_i\). On \(J\) the four outputs are equally likely. Off \(J\), \(l_i=m_i=U_i\). Thus the vectors \(l,m\) each have the uniform binary law, independent of \(t\). Conditional on a fixed sign vector \(Z\), one has \(l=m\) with probability exactly \(2^{-|J|}\).

If \(l,m\in F_t\), then
\[
1_A(t+q(U)+q(Z))=1_{\{l=m\}}.
\]
Indeed the queried point is the reflection of \(t+q(l)\) about \(t+q(m)\). Distinct occupied addresses give distinct physical points, and a nonconstant progression is forbidden. Equal addresses return the occupied site itself. The two decoded addresses are both available except on an event of probability at most \(2\varepsilon\), averaged over the signs. Conditional expectation and the triangle inequality therefore give a mean absolute error at most \(2\varepsilon\) in the uniform-address experiment. Restoring the original root adds at most \(\varepsilon\) for each fixed sign vector by the variation bound. This proves (1). [Lean decoder and restricted-fibre implication](SaturatedShiftDecoder.lean)

For (2), draw \(Z\) as the difference of two independent uniform binary words. Its active coordinates are chosen independently with probability \(1/2\), and conditional on them the signs are independent and unbiased. Average (1) and use \(\mathbb E 2^{-|J|}=(3/4)^s\). Expanding both convolutions identifies the overlap average with \(\|1_A*\mu\|_2^2/n\). Cauchy–Schwarz applied to the total mass \(n\) yields the support estimate.

## A sharp limit for positive Fourier kernels

**PROVED ON PAPER.** A different convolution on nearest-neighbor steps cannot improve the factor \(3/4\) uniformly by positivity alone. Let \(p\) be any probability law on \(\{-1,0,1\}^s\) for which \(P(\theta)=\sum_z p(z)e^{i z\cdot\theta}\) is nonnegative on the entire \(s\)-torus. For the full binary cube with step lengths \(1,3,\ldots,3^{s-1}\), one has \(C(q(z))/n=2^{-|\operatorname{supp}z|}\), and
\[
\sum_z p(z)2^{-|\operatorname{supp}z|}\ \ge\ (3/4)^s .
\]
No symmetry or product assumption on the law is needed beyond the stated positivity. For the dual certificate put probability \(3/4\) at angle zero and \(1/4\) at angle \(\pi\), independently in every coordinate. The Fourier moment of this law at \(z\) is exactly \(2^{-|\operatorname{supp}z|}\). Its atom at the origin contributes \((3/4)^s P(0)=(3/4)^s\) to the integral of \(P\), and all other contributions are nonnegative. The product nearest-neighbor law with probabilities \(1/4,1/2,1/4\) attains equality. The positivity assumption is over all phases; a kernel chosen using the specific spectrum of \(A\) can fall outside the class.

**LEAN-CHECKED.** Lean verifies the digit equality, its lifting to an integer equation in every dimension, and the implication for occupied addresses in any injectively labelled progression-free fibre. The expectation, Boolean boundary and Fourier arguments above are paper proofs. [Kernel report](../work/phase24_signed_shift_lean.log)

**COMPUTED.** A standard-library checker computed actual signed overlaps for every represented collection of one to three steps in every progression-free subset of \([0,13)\) with minimum zero. All 31,613 collections passed (1) and (2). The largest observed ratio of the mean absolute error to the fibre deficit was 1. A separate test on ternary cubes with one corner deleted used dimensions 3, 5 and 8. At dimension 8 the fibre deficit was \(1/256\), the largest mean signed error over prescribed supports was \(1/510\), and the normalized smoothed energy was \(166675/1671168\). The dual checks evaluate all parity moments through dimension six. [Exact checker](../work/phase24_signed_shift_profile.py) · [Transcript](../work/phase24_signed_shift_profile.log)
