# How accurately two separated integer sites can predict their addition carries

**PROVED ON PAPER.** Fix a radix \(q\ge2\). Choose a uniform ordinary addition row \(X+Y=Z\) from any collection of \(L=q^{2k}\exp[-o(k)]\) distinct rows in \([0,q^k)^3\). Give two separated encoders any fixed two of the three complete sites. At position \(i\) each encoder may compute its response using *all* digits of its own integer. The predicted bit at position \(i\) uses only the answers for position \(i\). For each of the following rules there is a sharp asymptotic fraction of carry bits predicted incorrectly.

| Allowed information per position | Sharp error |
| --- | ---: |
| One bit from each site, combined by XOR | \(1/4\) |
| One bit from each site, combined by any Boolean gate fixed for the position | \(1/6\) |
| An \(r\)-symbol message from one site, and the complete other site at the decoder, for fixed integer \(r\ge1\) | \(1/(4r)\) |

For every fixed \(\varepsilon>0\), obtaining error below the indicated fraction by \(\varepsilon\) has probability \(\exp[-\Omega_{q,r,\varepsilon}(k)]\), for every permitted protocol. A list of \(\exp(o(k))\) such protocols, allowing selection of the most accurate one after the fact, satisfies the same bound. In the other direction there is an explicit protocol within \(\varepsilon\) of the indicated rate except on an exponentially small fraction. In the third row the receiver needs only an \((r+1)\)-symbol message of its own for achievability. All statements apply to the dense ordinary three-role progression-free examples in the companion note. The lower bound on error concerns prediction of the *actual* path. Giving the decoder all the messages from both sites at once would allow a different communication protocol. [One-site bounds and dense cap examples](Entropy-balance-for-carrying-additions.md)

## From additions to comparisons

Use independent uniform summands modulo \(m=q^k\) as the reference law \(Q\), setting \(Z=X+Y\bmod m\). Any two roles are independent uniform. For the pair of summands put \(U=X,V=m-1-Y\). For an input and the output put \(U\) equal to that input and \(V=Z\). At each position \(1\le i\le k\) the outgoing carry is exactly

$$C_i=1_{\{U\bmod q^i>V\bmod q^i\}}.$$

For the two summands this rewrites the wrap condition on their low prefixes. For an input and output the low prefix wraps exactly when that of the input exceeds that of the output. Passing from \(Q\) to the chosen ordinary rows increases the probability of any event by at most \(q^{2k}/L=\exp[o(k)]\).

## A single comparison game

**PROVED ON PAPER.** Take independent uniform \(u,v\) in \([0,1]\) and ask the encoders to predict \(1_{\{u>v\}}\). The optimal errors are the three constants in the table.

**XOR.** Fix the second player's sign function \(b(v)\in\{-1,1\}\). The first player's best possible correlation with the target sign is \(\int_0^1|F(u)|\,du\), where \(F(u)=2\int_0^u b(v)\,dv-\int_0^1 b(v)\,dv\). Extend \(F\) antiperiodically by \(F(u+1)=-F(u)\). Its opposite endpoint values give a zero \(s\); its Lipschitz constant is 2. Thus \(|F(u)|\le2\,\mathrm{dist}(u,s+\mathbb Z)\), with integral \(1/2\). The success probability is at most \(3/4\), attained by comparing \(u\) with \(1/2\) and ignoring \(v\).

**Arbitrary two-bit gate.** Up to complementing local bits and the predicted result, a Boolean gate is constant, depends on one bit, is XOR, or tests membership in a rectangle. For a rectangle \(A\times B\) the predicted one is \(1_A(u)1_B(v)\), with success \(1/2+\int_{A\times B}\mathrm{sgn}(u-v)\,du\,dv\). For fixed measures this integral is maximized by a terminal interval \(A=(a,1)\) and an initial interval \(B=(0,b)\), since its integrand increases in \(u\) and decreases in \(v\). The complement case has the same optimum by exchanging the roles. The excess success for these intervals is

$$
(1-a)b-(b-a)_+^2.
$$

For \(a\ge b\) it is at most \(1/4\). For \(a<b\), the quadratic is strictly concave with maximum \(1/3\) at \((a,b)=(1/3,2/3)\). This proves the best success \(5/6\) and gives an attaining AND protocol.

**One-way \(r\)-symbol message.** Given a measurable sender class \(A\) with median \(t\), the receiver given \(v\) should compare \(t\) to \(v\). Its error charge from this class is exactly \(\int_A|u-t|\,du\): for a particular \(u\) the wrong \(v\)'s lie between \(u\) and \(t\). For a measurable set of length \(w\) this integral is at least \(w^2/4\), by integrating the tail measure \(|\{u\in A:|u-t|>s\}|\ge(w-2s)_+\). Summing for the at most \(r\) classes gives \(1/(4r)\) by Cauchy–Schwarz. Equal consecutive intervals attain equality. Their \(r\) medians partition the receiver's domain into \(r+1\) intervals, which suffice to implement its decision. For a standard simultaneous-response game the receiver can equivalently return a binary table of \(r\) entries specifying its decision for each possible message.

## Why nonlocal encoders cannot improve the rate

**PROVED ON PAPER.** Fix a block length \(b\) large enough in terms of the desired error tolerance and let \(B=q^b\). For \(i\ge b\), keep the \(b\) highest digits of \(U\bmod q^i,V\bmod q^i\). Denote the resulting independent uniform values in \([0,B)\) by \(u_i,v_i\). If they differ, their comparison gives \(C_i\), regardless of the discarded low digits. Make a finite game that accepts automatically when \(u_i=v_i\), and otherwise tests the protocol's prediction against \(1_{\{u_i>v_i\}}\).

Every one-copy finite strategy has success at most the corresponding continuous success plus \(1/B\). To see this, partition each continuous input into \(B\) equal intervals and play the finite strategy on the indices. The comparison is unchanged outside ties, and the tie event has probability \(1/B\). For an \(r\)-symbol one-way protocol the finite receiver's answer is a table with \(r\) bits. Conversely, to approximate the attaining continuous protocols on the finite inputs, apply their thresholds to \((u_i+1/2)/B,(v_i+1/2)/B\). Their finitely many thresholds and the same-index event affect at most \(O_r(1/B)\) probability. The probability of a correct prediction *and unequal indices* therefore differs from the corresponding continuous success by \(O_r(1/B)\).

Divide the indices \(i\ge b\) into residue classes modulo \(b\). Inside each class the questions are independent uniform digit blocks. For varying Boolean gates also subdivide by the gate's truth table, giving at most \(16b\) groups. When checking one group condition on every digit outside its blocks in both roles. Those outside digits are independent of the remaining two questions; after fixing them the encoders are arbitrary valid parallel-game strategies on the selected blocks. The definition allows answers to depend on all the player's own block values at once. Rao's threshold parallel repetition theorem for classical two-player games implies that winning above the one-copy value by any fixed amount has probability \(\exp[-\Omega(k')]\) on a group of size \(k'\). All input and answer alphabets are fixed for fixed \(r,q,\varepsilon\). [Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*](https://doi.org/10.1137/080734042)

Ignore the first \(b-1\) positions and groups of size below \(\varepsilon k/(128b)\); together they account for at most \(\varepsilon k/4\) positions for large \(k\). Choose \(b\) so the one-copy discrepancy is \(<\varepsilon/4\). If overall accuracy exceeds the claimed threshold by \(\varepsilon\), one remaining group exceeds its single-game value by a fixed amount. Each genuinely correct prediction is a win in the tie-accepting game on its block. Union over groups, candidate protocols, and transfer from \(Q\) establish the upper bound. For achievability use the threshold strategies on each block: count only correct nontied blocks, whose indicators within a residue class are independent, then apply the ordinary Bernoulli concentration bound and transfer from \(Q\). This proves the table. In contrast, three role-local bits can recover every digit without error by XOR: \(C_i=(\lfloor X/q^i\rfloor+\lfloor Y/q^i\rfloor+\lfloor Z/q^i\rfloor)\bmod2\) on ordinary rows.

**COMPUTED.** A standard-library checker exhausts the tie-accepting finite games on small comparison alphabets using independent optimizations for the three protocols. It also certifies the comparison identity on every modular input pair at three radices. [Checker](../work/phase44_comparison_games.py) · [Transcript](../work/phase44_comparison_games.log)
