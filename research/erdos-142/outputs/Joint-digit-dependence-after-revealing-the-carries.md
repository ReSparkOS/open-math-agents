# How much dependence remains after all the addition carries are known?

**PROVED ON PAPER.** Let \(U,V,W\subset[0,4^k)\) be ordinary integer sets with no nonconstant three-term progression. Let \(L>0\) be the number of triples \(u+v=w\), and sample one uniformly. Write \(C\) for its full carry sequence in base four, and \(B_i=(u_i,v_i)\) for the digit pair at position \(i\). Given \(C\), the two digits determine \(w_i\).

Use natural logarithms and define conditional dual total correlation, also called binding information, by
\[
 D=H(B_1,\ldots,B_k\mid C)-\sum_i H(B_i\mid C,(B_j)_{j\ne i}).
\]
Then
\[
             L\le \frac{8^k+2^k}{2}\,\exp(D).
\]
In particular a bound \(D\le k\log 2 -c\sqrt{k}\) would give \(L\le 16^k\exp(-c\sqrt k)\) for that class. Uniformity of the carries alone gives no bound on this dependence. The three-list formulation includes ordered rounded rows by putting \(U=V=A,\ W=2\cdot A+1\) and increasing the ambient length if necessary.

### The local count and the entropy calculation

**LEAN-CHECKED.** Fix the incoming and outgoing carries \(e,f\in\{0,1\}\). In one digit the equation is \(a+b+e=d+4f\). Over arbitrary choices of three cap subsets of \(\{0,1,2,3\}\), the exact maxima are the entries of
\[
                        M=\begin{pmatrix}5&3\\3&5\end{pmatrix}.
\]
The maximal possible digit sets are \(\{1,2\},\{0,1,3\},\{0,2,3\}\). The kernel checks the coverage of every cap mask, monotonicity, all four upper bounds, and attaining witnesses. [Lean proof](FourDigitCarryCounts.lean) · [Axiom reports](../work/phase41_carry_lean.log)

**PROVED ON PAPER.** Conditional on \(C=c\) and on all digits outside position \(i\), each of the three coordinate projections available at \(i\) must itself be a cap. Indeed the other digits of all three integers are fixed, so three digits in progression would be three actual sites in progression. Thus
\[
 H(B_i\mid C=c,B_{-i})\le \log M_{c_{i-1},c_i}.
\]
Here the conditional entropy averages over \(B_{-i}\), and \(c_0=c_k=0\). The complete carry is determined by the sampled row, so
\[
 \log L\le H(C)+\mathbb E\log\prod_i M_{C_{i-1},C_i}+D
          \le \log((M^k)_{00})+D .
\]
The second inequality is nonnegativity of relative entropy against the probability on carry paths proportional to the displayed product. The eigenvalues of \(M\) are 8 and 2, proving the claim. This sums over all carries and explicitly retains the possible dependence between different digit positions. For endpoints and middle from an arbitrary common cap, average its residual \(x+z-2y\) over translates first: some value \(t\) occurs at least \(|A|^3/O(N)\) times when \(A\subset[0,N)\). Translating the two endpoint lists by \(2N\) and taking \(W=2\cdot A+t+4N\) puts the problem in \([0,8N)\). Thus the stated square-root deficit on all these sets of rows would suffice for a square-root bound on the integer density. No such uniform estimate on \(D\) is asserted.

### Which kind of independence would suffice?

**PROVED ON PAPER.** If another random variable \(Z\) makes the \(B_i\) independent given \(C,Z\), then \(D\le H(Z\mid C)\). Indeed conditioning reduces each one-position entropy in the subtracted sum, while \(H(B\mid C)\le H(Z\mid C)+H(B\mid C,Z)\); the remaining difference is zero by the conditional independence. In particular, \(s\) independent-component choices per carry path give \(L\le s(8^k+2^k)/2\), even with different probabilities and different components on each path.

There are also actual cap triples with \(L=16^k\exp[-O(\sqrt k)]\). Take a Behrend cap in \([0,\lfloor4^k/16\rfloor)\), choose a most frequent residual, then use the translated lists above. The pigeonhole estimate gives the claimed number of rows. [Behrend's paper](https://doi.org/10.1073/pnas.32.12.331)

For these examples \(D\ge k\log2-O(\sqrt k)\), whereas the other commonly used dependence measure, conditional total correlation,
\[
                 \sum_i H(B_i\mid C)-H(B\mid C),
\]
is only \(O(\sqrt k)\). To see the latter compare the row law to the uniform law on every addition row in the full interval. There are \(4^k(4^k+1)/2\) such rows. Their digits are independent conditional on each carry path, since that path leaves a Cartesian product of allowed local symbols. The relative entropy of the cap-row law with respect to this full law is exactly the log ratio of the counts, \(O(\sqrt{k})\). Disintegrating over carries and using the product reference on each path bounds the conditional total correlation by this same quantity. The two dependence measures can therefore lead to very different conclusions on the same rows. A stronger obstruction to approximation by mixtures is proved in the [constant-precision rectangle note](Constant-precision-rectangles-after-revealing-addition-carries.md).

**COMPUTED.** Exact integer products of fibre multiplicities check the entropy inequalities on 603 nonempty cap-list instances. Three full-interval controls give both dependence measures zero conditional on carries. [Entropy checker](../work/phase41_joint_entropy.py) · [Output](../work/phase41_joint_entropy.log) · [Exact transition counts through base twelve](../work/phase41_carry_transition.py) · [Output](../work/phase41_carry_transition.log)
