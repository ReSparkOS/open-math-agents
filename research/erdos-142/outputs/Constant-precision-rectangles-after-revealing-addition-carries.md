# Constant-precision rectangles after revealing addition carries

**PROVED ON PAPER.** Fix a radix \(q\ge3\) and a precision \(0<\gamma\le1\). Let \(U,V,W\subset[0,q^k)\) be ordinary integer sets without nonconstant three-term arithmetic progressions. A genuine row is \(u+v=w\) with \(u\in U,v\in V,w\in W\). Even after the entire addition carry path is specified, a Cartesian product of digit choices containing a \(\gamma\) fraction of genuine rows has size at most a constant times the product of its one-digit cap capacities. The constant depends on \(q,\gamma\) alone.

### Statement

Write a carry path \(c_0,\ldots,c_k\), with \(c_0=c_k=0\) and \(c_i\in\{0,1\}\). Its local symbol sets are
\[
       E_{cd}=\{(x,y,z)\in[0,q)^3:x+y+c=z+qd\}.
\]
Define \(M_{cd}\) as the maximum number of symbols in \(E_{cd}\cap(X\times Y\times Z)\) over three ordinary one-digit caps. Let \(R=\prod_{i=0}^{k-1}R_i\), where \(\varnothing\ne R_i\subseteq E_{c_i c_{i+1}}\). Interpret the three digit strings in their given order, least significant digit first, to test whether the resulting integers lie in the three sets. If at least \(\gamma|R|\) rows pass, then
\[
        |R|\le K(q,\gamma)\prod_{i=0}^{k-1} M_{c_i c_{i+1}}.                 \tag{1}
\]
The sets \(R_i\) may couple all three digits arbitrarily within their own positions.

### Ternary subcubes

**PROVED ON PAPER.** Call \(i\) oversized when \(|R_i|>M_{c_i c_{i+1}}\). At each such position at least one of its three digit projections contains a proper arithmetic progression: otherwise the three projections would themselves be admissible digit caps in the maximum defining \(M\). Choose one obstructed projection, then choose representatives of the three projected values in order of increasing value. If there are \(s\) oversized positions, at least \(h=\lceil s/3\rceil\) have the same chosen projection. Use just those \(h\).

At each selected position partition \(R_i\) into its distinguished three-symbol set and singleton sets for all remaining choices. Freeze all other positions. This partitions \(R\) into uniform ternary cubes. Under the uniform measure on \(R\), the free dimension \(J\) is a sum of independent Bernoulli variables with probabilities \(3/|R_i|\), each at least
\[
                      p_q=\frac{6}{q(q+1)},
\]
since each carry transition has at most \(q(q+1)/2\) symbols. In particular \(J\) stochastically dominates \(\operatorname{Binomial}(h,p_q)\).

The genuine rows in each cube avoid every geometric line of length three. With the orientation specified above, an active digit in the common projection runs through its three terms in forward or reverse order; fixed digits are constant. Thus the three projected integers satisfy the ordinary midpoint equation by summing the digit equations with weights \(q^i\). Their endpoints differ in at least one digit, so the uniqueness of the fixed-width radix expansion makes the progression nonconstant. Only one common projection is needed for the contradiction.

Let \(g_d\) be the maximal density of a geometric-line-free subset of \(\{0,1,2\}^d\). Fixing the other digits gives the bound \(g_d\) for densities in dimensions at least \(d\). Consequently, for every \(d\ge1\),
\[
   \frac{\#\{\text{genuine rows in }R\}}{|R|}
    \le g_d+(1-g_d)\Pr[\operatorname{Binomial}(h,p_q)<d].                 \tag{2}
\]
The density Hales–Jewett theorem implies \(g_d\to0\), since every combinatorial line is a geometric line. For a quantitative choice, the ternary bound in Polymath's proof takes \(d\) at most a tower of twos of height \(O(\gamma^{-2})\) to obtain \(g_d\le\gamma/2\). [D. H. J. Polymath, *A new proof of the density Hales–Jewett theorem*, 2012](https://annals.math.princeton.edu/2012/175-3/p06)

Choose such a \(d\) and take \(h_0=\lceil\max(2d,8\log(2/\gamma))/p_q\rceil\). For \(h\ge h_0\), the binomial lower-tail estimate bounds the probability in (2) by \(\exp(-hp_q/8)\le\gamma/2\), giving a value strictly below \(\gamma\). Hence \(s\le3(h_0-1)\). Each oversized factor contributes a ratio at most \(q(q+1)/2\), since every \(M_{cd}\ge1\). This proves (1) with \(K(q,\gamma)=(q(q+1)/2)^{3(h_0-1)}\).

**A finite alternative at precision \(1/2\).** The exact Moser number in dimension six is 353, so \(g_6=353/729\). Equation (2) is strictly below \(1/2\) once the lower tail is less than \(23/752\). Exact binomial arithmetic then bounds the oversized position counts by 57, 102 and 159 for \(q=3,4,5\), respectively. [D. H. J. Polymath, *Density Hales–Jewett and Moser numbers*](https://arxiv.org/abs/1002.0374)

### Consequence for covers of actual integer rows

**PROVED ON PAPER.** Suppose at most \(r\) rectangles per carry path cover a fraction \(\beta>0\) of the \(L\) genuine rows, and every rectangle has precision at least \(\gamma\). Summing (1) over paths gives
\[
          \beta L\le rK(q,\gamma)(M^k)_{00}\le rK(q,\gamma)\rho(M)^k .
\]
Overlaps between rectangles are allowed. If instead the rectangles are disjoint and their union has precision at least \(\gamma\), discard those below precision \(\gamma/2\). They contain at most half of the genuine rows in the union by the volume bound. The same conclusion holds with \(\beta/2,\gamma/2\). The per-rectangle hypothesis or the disjointness condition matters when using this last argument.

The complement transformation \((x,y,z)\mapsto(q-1-x,q-1-y,q-1-z)\) sends \((c,d)\) to \((1-c,1-d)\). Thus \(M\) is symmetric with identical row sums \(\rho(M)\). Its \(00\) entry is strictly smaller than the unrestricted count \(q(q+1)/2\): retaining all the local rows \((x,0,x)\) would require a digit cap to contain the whole interval. The \(01\) entry is at most \(q(q-1)/2\), hence \(\rho(M)<q^2\).

For each large \(N=q^k\), choose a cap \(P\subset[0,N/10)\) of size \(N\exp[-O_q(\sqrt k)]\). Such caps follow from Behrend's lower bound. Put \(b=\max P\). Some \(t\in[-b,2b]\) has at least \(|P|^3/(3b+1)\) representations \(a+a'=a''+t\) in \(P\). Take \(U=V=P+b\), \(W=P+t+2b\). These are caps in \([0,N)\) with \(L\ge q^{2k}\exp[-O_q(\sqrt k)]\). For fixed \(\gamma\), covering a fraction \(\beta=\exp[-o(k)]\) of these genuine rows requires
\[
                       r\ge(q^2/\rho(M))^k\exp[-o(k)].
\]
This is a lower bound on the number of rectangles in such a description of the rows. It does not improve the upper bound for the integer Roth number. [F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*, 1946](https://doi.org/10.1073/pnas.32.12.331)

### Arbitrary digit probabilities and total variation

**PROVED ON PAPER.** Let \(P\) be uniform on the \(L>0\) genuine rows. Consider any distribution \(Q\) which first samples a compatible carry path and then samples from a mixture of at most \(r\) product distributions on that path. Each component may assign arbitrary probabilities to entire one-position symbols \((x_i,y_i,z_i)\). For any fixed \(\tau<1\), if \(\|P-Q\|_{\mathrm{TV}}\le\tau\), then for every \(\epsilon>0\)
\[
 r\ \ge\ \frac{(1-\tau)L}
 {2(M^k)_{00}\exp\!\left(\epsilon k+O_{q,\epsilon,\tau}(1)+O_{q,\tau}(\sqrt k)\right)}.       \tag{3}
\]
In particular, for the rich examples above, every sequence of such models with \(\limsup_{k\to\infty} k^{-1}\log r<\log(q^2/\rho(M))\) has total variation distance tending to one. For \(q=3,4,5\) the respective exponential bases \(q^2/\rho(M)\) are \(3/2,2,25/14\).

To prove (3), write \(B=q(q+1)/2\), \(M_i=M_{c_i c_{i+1}}\), and let \(H\) denote entropy in nats. Fix one product component \(\mu=\prod_i\mu_i\) giving the set \(S\) of genuine rows probability at least \(\gamma>0\). Choose \(0<\delta<1/(3B)\) sufficiently small that \(h_2(B\delta)+B\delta\log B<\epsilon\), where \(h_2\) is binary entropy. If at most \(M_i\) symbols have probability at least \(\delta\), the mass \(v\) of the remaining symbols is at most \(B\delta\). Separating the two parts gives \(H(\mu_i)\le h_2(v)+(1-v)\log M_i+v\log B\le\log M_i+\epsilon\).

Consequently every position with \(H(\mu_i)>\log M_i+\epsilon\) contains more than \(M_i\) symbols of individual mass at least \(\delta\). Select its ordered three-symbol progression as in (2), retaining at least one third of the exceptional positions with a common projection. At each retained position split its law into a uniform draw from the distinguished triple with probability \(3\delta\) and the remaining probability law otherwise. These choices are independent. Conditioning on the split flags and on all choices outside the flagged triples again gives a uniform ternary cube. Thus (2) applies with \(p_q\) replaced by \(3\delta\). Since \(\mu(S)\ge\gamma\), at most \(t=t(q,\gamma,\epsilon)\) positions can have exceptional entropy. In particular
\[
                       H(\mu)\le\sum_i\log M_i+\epsilon k+t\log B.
\]

For \(X\sim\mu\), the random variables \(-\log\mu_i(X_i)\) are independent, each with variance at most \(4B/e^2\), using \(x\log^2(1/x)\le4/e^2\) on \([0,1]\). For \(0<\eta<1\), Chebyshev's inequality puts mass at least \(1-\eta\) on a set of at most \(\exp(H(\mu)+2\sqrt{Bk/(\eta e^2)})\) words. Indeed each word in the indicated lower-surprisal set has at least the reciprocal of this cardinality bound in probability.

Take \(\gamma=\eta=(1-\tau)/4\). Let \(T\) be the union of these small sets over the components putting mass at least \(\gamma\) on \(S\). A discarded component gives \(S\setminus T\) mass at most \(\gamma\), and every retained component gives it mass at most \(\eta\). Since \(P(S)=1\), total variation gives \(P(T)\ge1-\tau-\gamma-\eta\ge(1-\tau)/2\). Summing the cardinality bounds over at most \(r\) components on each path yields (3). For the stated consequence, a failure of convergence to distance one would give a fixed \(\tau<1\) and a subsequence on which (3) holds for arbitrarily small fixed \(\epsilon\).

**COMPUTED.** The referee computes the four one-digit capacities exactly for \(q=3,4,5\). For two ternary digits it checks 16,072 rectangle-and-cap choices and 5,400 geometric-line projection tests, including reversed and mixed directions. It tests nonuniform digit probabilities against the ternary-cube estimate and verifies the three explicit binomial thresholds by rational arithmetic. [Python referee](../work/phase41_rank_carry_rectangles.py) · [Transcript](../work/phase41_rank_carry_rectangles.log)
