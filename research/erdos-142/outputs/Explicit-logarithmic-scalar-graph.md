# An explicit progression-free scalar graph on logarithmically many inputs

**PROVED ON PAPER.** For every sufficiently large prime \(p\), there is an explicitly evaluable separable function \(f:\mathbb F_p^d\to\mathbb F_p\) whose entire graph contains no proper three-term arithmetic progression and for which
\[
 d=\frac{\log_2 p}{8\log_2 3}-O(\log\log p).
\]
At \(p=2^{521}-1\) the formula below gives a certified graph on **39 inputs**. The construction shares one squared-norm counter across all inputs and uses the field-coordinate progression equations to save one bit per input.

## The function

Put \(w=\lceil\operatorname{bitlength}(p)/4\rceil\), \(B=2^w\), \(m=B/2\). Write the ordinary representative \(0\le x<p\) in four base-\(B\) digits \(v_0,\ldots,v_3\), least significant first. Its first bit is \(\lfloor2x/p\rfloor\). For each of its first three digits record the upper bit \(b_j=\lfloor v_j/m\rfloor\), and set \(u_j=v_j-mb_j\). Set \(u_3=v_3\), allowing this most significant residual to use the entire digit range.

Interpret the resulting four bits in the displayed order as consecutive ternary digits, with the half-interval bit least significant, to obtain \(h(x)\). Set \(E(x)=\sum_{j=0}^3u_j^2\) and \(R=3^4\). For \(x=(x_0,\ldots,x_{d-1})\) define
\[
 f(x)=\sum_{i=0}^{d-1}\big(R^i h(x_i)+R^d E(x_i)\big)\pmod p.
\]
This is separable as written. Univariate interpolation on the prime field also represents it by a polynomial of total degree at most \(p-1\). No table of \(p^d\) entries must be stored.

A sufficient exact condition is
\[
 R^d\big[1+2d\{3(m-1)^2+(B-1)^2\}\big]<p. \tag{1}
\]
The same construction can split the most significant digit too. Then \(h(x)\) has five ternary digits, \(R=3^5\), and all residual digits are less than \(m\). Its sufficient condition is
\[
 3^{5d}\big[1+8d(m-1)^2\big]<p. \tag{2}
\]

## Proof for the full graph

Suppose that \(x,y,z\) are in a graph progression, in that order. The two endpoint values and twice the middle value are compared using the ordinary formula above before reduction. Twice the largest possible value is at most the left side of (1) minus one, since the lower \(4d\) ternary positions contain only zeros and ones. Therefore \(f(x)+f(z)=2f(y)\) as integers.

At the units ternary position the endpoint-bit discrepancy lies between \(-2\) and \(2\) and is divisible by three. It vanishes and all three bits agree. Dividing out each position successively proves equality of all bits. What remains is the **midpoint equality** \(\sum_i E(x_i)+\sum_i E(z_i)=2\sum_i E(y_i)\). The three energy totals need not be assumed identical.

In each input coordinate, the common half-interval bit puts all three representatives in an interval of diameter at most \((p-1)/2\). Their field midpoint relation is consequently an integer midpoint relation. The common upper bits cancel on subtracting twice the middle input from the two endpoints. In residual digit zero the discrepancy has absolute value at most \(2m-2<B\), and it is divisible by \(B\); hence it vanishes. Divide the integer identity by \(B\) and repeat for residual digits one and two. The remaining equality is precisely the integer midpoint equation at digit three. This explains why its upper bit can be omitted.

For any one of these digit progressions write its middle as \(a\) and endpoints as \(a-t,a+t\). Its contribution to the energy discrepancy is \(2t^2\). The sum over **all** inputs and digits is zero, forcing every \(t=0\). Together with the common bits this implies \(x=y=z\). The same proof with the extra upper bit proves (2).

## Rate and numerical certificate

Write \(L=\log_2p\). Since \(w=L/4+O(1)\), the base-two logarithms of the left sides of (1) and (2) are respectively
\[
 (4\log_2 3)d+\tfrac12L+\log_2 d+O(1),
 \qquad
 (5\log_2 3)d+\tfrac12L+\log_2 d+O(1).
\]
Thus the largest certified dimensions in the two formulas are \(L/(8\log_2 3)-O(\log L)\) and \(L/(10\log_2 3)-O(\log L)\). Every fixed smaller positive rate is achieved for all sufficiently large primes.

**COMPUTED.** At \(p=2^{521}-1\), \(w=131\). The exact integer bound in (1) has 517 bits at \(d=39\) and 523 at \(d=40\); in (2) it has 514 bits at \(d=31\) and 522 at \(d=32\). The checker verifies primality by Lucas–Lehmer and implements both full-domain functions. It tests 256 actual modular progressions per variant at the Mersenne prime. In smaller models using a separately specified prime for the output, exhaustive enumeration tests 148,684 proper ordered input progressions per variant. The symbolic proof establishes the graph property on all \(p^{39}\) inputs at the Mersenne prime. [Executable certificate](../work/phase31_joint_norm_graph.py) · [Transcript](../work/phase31_joint_norm_graph.log)

**PROVED ON PAPER.** Encoding these \(d+1\) coordinates in ordinary radix \(2p-1\) gives \(p^d\) progression-free integers below \(N=(2p-1)^{d+1}\). If \(d/L\to\lambda\), the base-two log-density loss divided by \(\sqrt{\log_2N}\) tends to \((1+\lambda)/\sqrt\lambda\). Formula (1) gives \(3.841687940\) to nine decimal places, and (2) gives \(4.232341903\). These coefficients are larger than the current project's planar lower-bound coefficient. The gain here is the explicit logarithmic dimension for full scalar graphs. [Integer transfer argument](Compressed-finite-field-graphs.md) · [Planar integer bound](Ridge-fine-integer-lower-bound.md)
