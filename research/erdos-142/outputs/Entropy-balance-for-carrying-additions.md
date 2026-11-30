# What one complete integer reveals about its addition carries

**PROVED ON PAPER.** Let \(q\ge2,\ k\ge1,\ m=q^k\). Choose uniformly from any nonempty collection of \(L\) distinct ordinary rows \(X+Y=Z\) in \([0,m)^3\). Write \(C=(C_1,\ldots,C_k)\) for the outgoing carries, including the final zero, and \(\Delta=\log(m^2/L)\). All entropies use natural logarithms. For any one complete integer \(R=X,Y,\) or \(Z\),

$$
\left|H(C\mid R)-k\bar h_q\right|
\le (\log q)\sqrt{k\Delta/2}+\Delta,\qquad
\bar h_q=\frac1q\sum_{j=0}^{q-1}h(j/q),
$$

where \(h\) is binary entropy. There is a sharp asymptotic interpretation. For fixed \(q\) and \(\Delta=o(k)\), a list of carry words chosen separately for *each value* of \(R\), with fewer than \(\exp[k(\bar h_q-\varepsilon)]\) entries per value, captures an exponentially small fraction of the rows. Lists of size \(\lceil\exp[k(\bar h_q+\varepsilon)]\rceil\) can capture all but an exponentially small fraction. Both assertions hold when all three integer sets avoid nonconstant three-term progressions. The rate at \(q=2\) is half a bit per digit.

## Reference law and exact list estimate

The unconditioned carry process for independent uniform summands is Holte's classical Markov chain. Here the conditional process given any one role provides the reference likelihood. [Persi Diaconis and Jason Fulman, *Carries, shuffling, and symmetric functions*](https://arxiv.org/abs/0902.0179)

Take independent uniform \(X,Y\) modulo \(m\) as reference law \(Q\), and set \(Z=X+Y\bmod m\). In the ordinary-row law \(P\) all coordinates agree with those under \(Q\), restricted to \(L\) endpoint pairs, so \(D(P\Vert Q)=\Delta\). At reference law and given all of \(X\), the next carry, with digit \(j=X_i\) and incoming bit \(c=C_i\), has probability \((j+c)/q\) of being one. This follows by exposing the independent uniform next digit of \(Y\). The same holds with \(Y\). Given all of \(Z\), the digits of \(X\) are independent uniform. The next carry is one exactly when \(X_i+c>Z_i\), yielding probability \((q-1-Z_i+c)/q\). These recursions give the full conditional law of the path. Digits here are least significant first, and \(C_0=0\).

Under \(Q\) the negative log conditional path probability \(S=-\log Q(C\mid R)\) is the sum of one-bit surprisals in \([0,\log q]\). Given the joint past, the fresh role digit is uniform and the next bit has the probabilities just stated. For either incoming bit the conditional mean is \(\bar h_q\), since \(h(0)=h(1)=0\). The conditional Hoeffding bound gives \(\log E_Q\exp[t(S-k\bar h_q)]\le kt^2(\log q)^2/8\). Changing measure gives \(|E_P S-k\bar h_q|\le(\log q)\sqrt{k\Delta/2}\), using \(E_P F\le D(P\Vert Q)+\log E_Q e^F\). Finally \(E_P S-H_P(C\mid R)\) is the expected relative entropy of the two conditional path laws. It lies between zero and \(\Delta\) by the chain rule. This proves the entropy bound.

For any \(s>0\) define

$$
G_q(s)=q^{-1}\sum_{j=0}^{q-1}[(j/q)^{1+s}+(1-j/q)^{1+s}].
$$

For every choice of lists \(\mathcal L(r)\) of at most \(M\) carry paths,

$$
P(C\in\mathcal L(R))\le e^\Delta\,[M^sG_q(s)^k]^{1/(1+s)}.
$$

Indeed \(E_Q[Q(C\mid R)^s]=G_q(s)^k\). Integrate the last digit and bit first: the two conditional probabilities contribute their \(1+s\) powers and the uniform digit averages them to \(G_q(s)\) independent of the incoming bit. Iterate. Hölder on each list, followed by concavity of the \(1/(1+s)\) power, gives the estimate under \(Q\). Restriction to the event defining \(P\) costs at most \(e^\Delta\). As \(s\downarrow0\), \(-\log G_q(s)/s\to\bar h_q\); this gives the lower list threshold. For its converse list all paths with \(Q(C\mid r)\ge\exp[-k(\bar h_q+\varepsilon)]\). Each list has size at most the reciprocal threshold, and the Hoeffding tail of \(S\), multiplied by \(e^\Delta\), bounds the missed fraction. Predetermined endpoint information or calculation time is unrestricted.

## Predicting the bits approximately

**PROVED ON PAPER.** There is also a sharp Hamming-error threshold. For fixed \(q\) and \(\Delta=o(k)\), give a decoder any one complete role value. Even if it proposes \(\exp(o(k))\) different paths for that value, its closest path misses at least \((1/4-\varepsilon)k\) carry bits except on an exponentially small fraction of rows, for each fixed \(\varepsilon>0\). A single explicit prediction achieves at most \((1/4+\varepsilon)k\) errors outside an exponentially small fraction.

Under \(Q\) and given \(R=r\), let \(r'=r\) for an input role and \(r'=m-1-r\) for the output. The marginal probability \(Q(C_i=1\mid R=r)\) equals \(v_i=(r'\bmod q^i)/q^i\). For an input the other low prefix is uniform and has to exceed \(q^i-1-(r\bmod q^i)\). For the output the first input low prefix is uniform and has to exceed \(r\bmod q^i\). The best individual bit is therefore \(1_{\{v_i>1/2\}}\), with either choice at equality. The minimum conditional expected number of errors is \(\mu(r)=\sum_{i=1}^k\min(v_i,1-v_i)\). Under uniform \(R\) the \(i\)th mean is \(1/4\) if \(q\) is even and \((1-q^{-2i})/4\) if \(q\) is odd, by summing the triangle function on the whole \(q^i\)-grid. Changing one digit \(j\), numbered from zero, alters \(\mu\) by at most \(\sum_{i>j}(q-1)q^{j-i}\le1\). Thus bounded differences put \(\mu(R)\) within \(o(k)\) of \(k/4\), with exponentially small tails at each fixed positive linear tolerance.

With the complete \(r\) fixed, the two possible incoming carry states give next-bit Bernoulli probabilities differing by \(1/q\). Couple two chains by the same uniforms for their transitions. Once equal they stay equal, and a difference at bit \(i\) survives \(j\) more steps with probability \(q^{-j}\). Hence for any fixed predicted word the Doob martingale of its Hamming loss, exposing successive bits, has conditional increment range at most \(\sum_{j\ge0}q^{-j}=q/(q-1)\). Hoeffding bounds its deviations by \(2\exp[-2u^2(q-1)^2/(kq^2)]\) at tolerance \(u\). Every predicted word has conditional mean at least \(\mu(r)\), and the explicit prefix-majority word has exactly that mean. Apply a union bound to candidate words conditional on \(r\) and then transfer from \(Q\) to \(P\) at cost \(e^\Delta\). This proves both directions. The argument permits independent choices of entire lists for each value of the given role.

## Exact balance without conditioning on the full path

**PROVED ON PAPER.** Let \(P_i\) now denote the triple of all three *lower digit prefixes* at position \(i\), which determines \(C_i\). Let \(T_i=\sum_R H(R_i\mid P_i)\), \(B_i=H(C_{i+1}\mid P_i)\), and \(J_i=\sum_R I(R_i;C_{i+1}\mid P_i)\). Let \(E_i^+\) be the sum of the three pairwise digit mutual informations conditional on \(P_i,C_{i+1}\). Put

$$
A=\sum_R H(R)-\sum_i T_i
=\sum_{i,R}I(R_i;P_i\mid R_{<i})\ge0.
$$

Then the three whole-role pairwise mutual informations satisfy the identity

$$
\sum_{\{R,S\}}I(R;S)
= 2A+\sum_i\left[E_i^+-(3B_i-2J_i)\right].
$$

At each digit, the modular equation with known incoming carry makes any two digits determine the third. Thus three times their joint conditional entropy equals twice \(T_i\) minus the sum of their three pairwise mutual informations. Exposing the outgoing carry decreases the joint entropy by \(B_i\) and \(T_i\) by \(J_i\). Summing over \(i\) proves the identity. This only exposes the *next* carry against its actual digit history.

It gives a criterion for using an ordinary one-coordinate inequality. For example, the real-coordinate estimate with \(\alpha=1/(24576\log(2q))\) gives \(E_i^+\ge\alpha(T_i-J_i)\), because after exposing the outgoing carry the three digits satisfy an ordinary scalar equation with known constant. Hence, when each role has at most \(n\) values,

$$
3\log L\le (2-\alpha)(3\log n-A)
  +\sum_i\big[3B_i-(2-\alpha)J_i\big].
$$

The final term is observable one digit at a time. In particular, any saving obtained using this estimate has to control the outgoing carry's *joint* information beyond the three single-role digit disclosures. [Scalar real-coordinate entropy bound](Coordinate-alphabet-limits-for-spherical-addition.md)

## The balance on dense progression-free input

**PROVED ON PAPER.** With \(q\) fixed and \(\Delta=o(k)\),

$$
k^{-1}\sum_i(3B_i-2J_i)
\ \longrightarrow\ 6\bar h_q-3h((q-1)/(2q))>0.
$$

Under the reference \(Q\), at any particular joint past the next two input digits are independent uniform. The probability of a carry is either \((q-1)/(2q)\) or its complement, according to \(C_i\). After revealing any single role digit, the mean binary entropy is \(\bar h_q\). Thus this formula is exact under \(Q\). For \(P\), the sum of the relative entropies of the two-input digit laws conditional on each joint past from uniform is \(\Delta\), by the chain rule (the joint past contains exactly the same information as the two input prefixes). The average total variation over positions and histories tends to zero by Pinsker. The maps to the third digit and the outgoing carry depend only on the incoming carry. Uniform continuity and boundedness of entropy on a fixed finite alphabet imply that the two conditional entropy averages converge to their reference values. For \(q=2\), \(2\bar h_q=\log2>h(1/4)\). For \(q\ge3\), the expansion of \(-\log x\) through its second term around one gives \(h(x)\ge(5/2)x(1-x)\), hence \(\bar h_q\ge(5/12)(1-q^{-2})\ge10/27>(\log2)/2\).

In contrast, the total of the three whole-role pairwise mutual informations is at most \(3\Delta\), because their joint entropy is \(\log L\) and each role entropy is at most \(\log m\). The sum of the local mutual informations *before* revealing the carry and the nonnegative term \(2A\) together equal this total. Consequently the positive first-order local charge survives even after all three single-digit disclosures have been accounted for.

There exist families of genuine integer rows with \(\Delta=O_q(\sqrt k)\) and all three roles progression-free. Take a Behrend cap \(U\subset[0,m/10)\) of size \(m\exp[-O_q(\sqrt k)]\). Among the \(O(m)\) values of \(x+y-z\) on \(U^3\) one value occurs \(\gg |U|^3/m\) times. Independent interval shifts of the three copies make these rows exact additions with nonnegative coordinates below \(m\). For instance if \(b=\max U\) and the popular value is \(t\), use \(U+b,U+b,U+2b+t\); here \(-b\le t\le2b\). These cap inputs achieve the reference carry rates in all three roles. Any method exploiting their progression-freeness therefore requires additional structure beyond a short per-site list of carry paths or a sublinear residual in the displayed local balance. [Earlier construction and per-path rectangle bounds](Constant-precision-rectangles-after-revealing-addition-carries.md)

**COMPUTED.** The standard-library checker tests the conditional carry law and its second through fourth moments exactly on four finite modular tables. It verifies the local and global entropy identities by prime factorization, and counts optimum one-word lists on an interval and two ordinary cap examples. The five-site example has 13 genuine rows, of which the largest successful totals using one path per value are respectively 10, 10 and 11 for the three choices of role. A separate sparse ternary example shows why the density hypothesis matters: knowing its output predicts every path. [Checker](../work/phase44_carry_entropy.py) · [Transcript](../work/phase44_carry_entropy.log)
